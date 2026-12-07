"""Extract the original runs and make plot/table CSVs using the standard library.

Run from any directory with Python 3.12 or later. No numerical fit is rerun.
All observed values come from the archive. NUMBER_MAP.json is used only for
printed-precision comparisons. The optional screening allowance is not stored
as a run field, so the archive-only figure omits that band.
"""

import argparse
import csv
import hashlib
import io
import json
import re
import statistics
import tarfile
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / 'data'
EXTRACT = ROOT / '_internal/extract'
CSV_DIR = HERE / 'csv'
D = Decimal
CHECKS = []
SOURCES = {}
CACHE = {}
MAP = {}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def extract_archive(force=False):
    archive = DATA / 'original_runs.tar.gz'
    digest = sha(archive.read_bytes())
    expected = (DATA / 'SHA256SUMS.txt').read_text().split()[0]
    if digest != expected:
        raise ValueError('Archive checksum does not match SHA256SUMS.txt')
    EXTRACT.mkdir(parents=True, exist_ok=True)
    with tarfile.open(archive, 'r:gz') as tf:
        members = tf.getmembers()
        for member in members:
            target = (EXTRACT / member.name).resolve()
            if not target.is_relative_to(EXTRACT.resolve()):
                raise ValueError('Archive path escapes extraction directory')
            if not (member.isfile() or member.isdir()):
                raise ValueError('Archive contains a nonregular entry')
        if force or any(not (EXTRACT / m.name).exists() for m in members):
            tf.extractall(EXTRACT, filter='data')
        for member in members:
            if member.isfile():
                if sha((EXTRACT / member.name).read_bytes()) != sha(tf.extractfile(member).read()):
                    raise ValueError(f'Extracted file differs from archive: {member.name}')
    return digest, sum(m.isfile() for m in members)


def read_json(name):
    if name not in CACHE:
        payload = (EXTRACT / name).read_bytes()
        SOURCES[name] = sha(payload)
        CACHE[name] = json.loads(payload, parse_float=D)
    return CACHE[name]


def pointer(obj, path):
    for key in path.strip('/').split('/') if path else []:
        key = key.replace('~1', '/').replace('~0', '~')
        obj = obj[int(key)] if isinstance(obj, list) else obj[key]
    return obj


def number(value):
    return value if isinstance(value, D) else D(str(value))


def write_csv(name, rows):
    rows = list(rows)
    if not rows:
        raise ValueError(f'Empty CSV: {name}')
    with (CSV_DIR / f'{name}.csv').open('w', newline='', encoding='utf-8') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def read_csv(name):
    with (CSV_DIR / f'{name}.csv').open(newline='', encoding='utf-8') as stream:
        return list(csv.DictReader(stream))


def record(label, actual, expected, passed, detail=''):
    CHECKS.append(dict(item=label, archive_value=str(actual), printed_value=str(expected),
                       result='PASS' if passed else 'FAIL', detail=detail))


def check_mapped(key, value=None):
    row = MAP[str(key)]
    source = row['source']
    if value is None:
        value = number(pointer(read_json(source['file']), source['pointer']))
        operation = source.get('operation', '')
        if operation == 'absolute value':
            value = abs(value)
        elif operation == 'multiply seconds by 1000':
            # Preserve the original binary64 seconds-to-ms rounding path.
            # Decimal-only conversion lands exactly on two rounding ties.
            value = D.from_float(float(value) * 1000)
        elif operation == 'multiply by 100':
            value *= 100
        elif operation:
            raise ValueError(f'Explicit operation needed for {key}')
    expected_text = row['printed'].replace('\u2212', '-')
    match = re.search(r'[+-]?\d+(?:\.\d+)?(?:e[+-]?\d+)?', expected_text)
    if not match:
        raise ValueError(f'No numerical printed value for {key}')
    expected = D(match.group())
    actual = number(value)
    rounded = actual.quantize(D(1).scaleb(expected.as_tuple().exponent))
    passed = actual < expected if expected_text.startswith('<') else rounded == expected
    record(f'{key} {row["quantity"]}', actual, row['printed'], passed,
           source['file'] + '#' + source['pointer'])
    return rounded


def printed(key, value=None, signed=False):
    value = check_mapped(key, value)
    return ('+' if signed and value >= 0 else '') + format(value, 'f')


def sci(value):
    mantissa, exponent = format(number(value), '.5E').split('E')
    return rf'{mantissa}\times10^{{{int(exponent)}}}'


def math_cell(value, status=''):
    suffix = r'^{\dagger}' if status == 'AlmostSolved' else ''
    return '$' + str(value) + suffix + '$'


def make_figure1():
    curves = []
    for name in ('target_curves', 'curvature_zoom_curves'):
        path = f'figure1/{name}.csv'
        raw = (EXTRACT / path).read_bytes()
        SOURCES[path] = sha(raw)
        curves.append(list(csv.DictReader(io.StringIO(raw.decode()))))
    target, curvature = curves
    rows = []
    for i in range(max(len(target), len(curvature))):
        row = {}
        for prefix, source, fields in (
            ('objective', target, ('P_MW', 'f_t0', 'f_t2', 'f_t8')),
            ('curvature', curvature, ('P_MW', 'q_t0', 'q_t2', 'q_t8')),
        ):
            for field in fields:
                row[f'{prefix}_{field}'] = source[i][field] if i < len(source) else 'nan'
        rows.append(row)
    write_csv('figure1', rows)
    copied = read_csv('figure1')
    for prefix, original, fields in (
        ('objective', target, ('P_MW', 'f_t0', 'f_t2', 'f_t8')),
        ('curvature', curvature, ('P_MW', 'q_t0', 'q_t2', 'q_t8')),
    ):
        count = sum(copied[i][f'{prefix}_{field}'] == row[field]
                    for i, row in enumerate(original) for field in fields)
        record(f'Figure 1 {prefix} coordinate cells', count, len(original)*len(fields),
               count == len(original)*len(fields), 'Exact CSV text; map F1/F2 supplies curves, not rounded scalar values')
    return len(target), len(curvature)


def make_interval():
    pred = read_json('4.1_predictions/predictions-before-fitting.json')
    ref = read_json('4.2_table1/reference_60digit/reference-results.json')
    qp = read_json('4.2_table1/qp_refinement/refinement.json')['results']
    followup = read_json('4.2_table1/qp_refinement/refinement-followup.json')['results']
    ts = [number(x['t']) for x in ref['rows'][:-1]]
    slope = number(ref['rows'][2]['prediction_relative_percent']).quantize(D('.001'))
    predictions, errors, table = [], [], []
    for i, (p, r) in enumerate(zip(pred['rows'][:-1], ref['rows'][:-1])):
        assert number(p['t']) == number(r['t'])
        t, pv, rv = number(p['t']), number(p['predicted_integrated_loss']), number(r['reference_integrated_loss'])
        law_error = number(r['prediction_relative_percent'])
        recomputed = (pv / rv - 1) * 100
        assert abs(recomputed-law_error) < D('1e-50')
        predictions.append(dict(t=t, predicted_loss=pv, reference_loss=rv))
        errors.append(dict(t=t, signed_error_percent=law_error, linear_guide_percent=slope*t))
        row = dict(t=format(t.normalize(), 'f'), predicted=math_cell(sci(pv)), reference=math_cell(sci(rv)),
                   law_percent=math_cell(printed(22+i)))
        check_mapped(10+i, pv)
        check_mapped(16+i, rv)
        for j, q in enumerate(sorted((q for q in qp if q['t'] == t), key=lambda x:x['n'])):
            key = 28 + i*3+j
            row[f'qp_{q["n"]}'] = math_cell(printed(key, q['reference_difference_percent']), q['status'])
            expected_status = 'AlmostSolved' if '\u2020' in MAP[str(key)]['printed'] else 'Solved'
            record(f'Table 1 t={t} n={q["n"]} status', q['status'], expected_status, q['status'] == expected_status)
        table.append(row)
    write_csv('table1_predictions', predictions)
    write_csv('table1_error', errors)
    write_csv('table1', table)
    all_qp = qp + followup
    nodes = sorted({q['n'] for q in all_qp})
    wide = []
    for n in nodes:
        row = dict(nodes=n)
        for i,t in enumerate(ts):
            found = next((q for q in all_qp if q['n'] == n and q['t'] == t), None)
            row[f't{i}_percent'] = found['reference_difference_percent'] if found else 'nan'
            for status in ('Solved', 'AlmostSolved'):
                row[f't{i}_{status}'] = (found['reference_difference_percent']
                                        if found and found['status'] == status else 'nan')
        wide.append(row)
    write_csv('qp_refinement', wide)
    check_mapped(46)
    check_mapped('A9', slope)
    record('Six displacements', ', '.join(map(str, ts)), MAP['A12']['printed'],
           ts == [D(x.strip()) for x in MAP['A12']['printed'].split(',')])
    expected_nodes = list(map(int, re.findall(r'\d+', MAP['A13']['printed'])))
    record('Node counts', nodes, expected_nodes, nodes == expected_nodes)
    record('Corrected fits feasible', sum(q['post_lift_feasible'] for q in all_qp), len(all_qp),
           all(q['post_lift_feasible'] for q in all_qp))
    return ts, nodes, ref, slope


def make_timing_screening():
    summary = read_json('4.3_timing_screening/summary.json')
    trials = read_json('4.3_timing_screening/timing-trials.json')
    queries = read_json('4.3_timing_screening/timing-queries.json')
    rows, table = [], []
    methods = {'law':'Prediction', 'patch':'Moment fit', 'qp':'Quadratic-program fit'}
    for count in sorted({x['count'] for x in summary['timing']}):
        row = dict(queries=count)
        for method in methods:
            i, item = next((i,x) for i,x in enumerate(summary['timing']) if x['count']==count and x['method']==method)
            for field in ('preparation_seconds', 'query_wall_seconds', 'total_wall_seconds'):
                actual = statistics.median(x[field] for x in trials if x['method']==method and x['count']==count)
                assert actual == item[field]['median']
            row[f'{method}_median_total_ms'] = item['total_wall_seconds']['median'] * 1000
            check_mapped(54+3*i)
            if count == max(x['count'] for x in summary['timing']):
                table.append(dict(method=methods[method], preparation_ms=printed(52+3*i),
                                  queries_ms=printed(53+3*i), total_ms=printed(54+3*i)))
        rows.append(row)
    write_csv('timing', rows)
    write_csv('table2', table)
    count = max(x['count'] for x in queries)
    repetition = min(x['repetition'] for x in queries)
    grouped = {method:{x['index']:x for x in queries if x['method']==method and x['count']==count
                       and x['repetition']==repetition} for method in ('law','patch')}
    budget = number(read_json('4.1_contact/FINAL_MATH_CHECKS.json')['rmse_budget_to_integral'])
    screen, disagree = [], []
    for index, law in sorted(grouped['law'].items()):
        fit = grouped['patch'][index]
        assert law['t'] == fit['t'] and fit['success']
        bad = (law['loss'] <= budget) != (fit['loss'] <= budget)
        row = dict(query_index=index, t=law['t'], predicted_loss=law['loss'], fitted_loss=fit['loss'],
                   budget=budget, disagreement=int(bad),
                   disagreement_predicted=law['loss'] if bad else 'nan',
                   disagreement_fitted=fit['loss'] if bad else 'nan')
        screen.append(row)
        if bad: disagree.append(row)
    write_csv('screening', screen)
    stored = next(x for x in summary['screening'] if x['count']==count)
    assert len(disagree) == stored['law_patch_disagreement_count']
    for row, src in zip(disagree, stored['disagreements']):
        assert row['t'] == src['t'] and row['predicted_loss'] == src['predicted_loss'] and row['fitted_loss'] == src['fitted_loss']
    for key in (48, 88, 89, 90): check_mapped(key)
    record('Screening agreement', count-len(disagree), MAP['A4']['printed'],
           count-len(disagree)==int(MAP['A4']['printed'].split()[0]), 'Matched repetition and query index')
    CHECKS.append(dict(item='Screening optional allowance', archive_value='No stored allowance field',
                       printed_value=MAP['A5']['printed'], result='NOT STORED',
                       detail='The optional band is omitted; budget and disagreement are plotted from archive fields.'))
    return count, budget, disagree


def make_dispatch():
    summary = read_json('4.3_dispatch/dispatch-summary.json')
    summaries = {x['t']:x for x in summary['summary']}
    records = []
    for folder in ('primary','confirmation','pooled-validation'):
        for path in sorted((EXTRACT/'4.3_dispatch'/folder).glob('*.json')):
            item = read_json(path.relative_to(EXTRACT).as_posix())
            if 'best' in item:
                assert item['best']['feasible']
                records.append((item['t'], folder, item['seed'], item['variant'], item, path.relative_to(EXTRACT).as_posix()))
    records.sort(key=lambda x:x[:4])
    pairs = sorted(((abs(p['dJ']), item['t'], p['phase'], p['seed'])
                    for item in summary['summary'] for p in item['paired']), key=lambda x:x[0])
    zero_count = sum(x[0]==0 for x in pairs)
    rows = []
    for i, (t,phase,seed,variant,item,path) in enumerate(records):
        interval = summaries[t]['projection_interval']
        pair = pairs[i] if i<len(pairs) else None
        rows.append(dict(record_index=i+1, t=t, phase=phase, seed=seed, variant=variant,
                         P1_MW=item['best']['x'][0],
                         P1_original_MW=item['best']['x'][0] if variant=='original' else 'nan',
                         P1_surrogate_MW=item['best']['x'][0] if variant=='surrogate' else 'nan',
                         correction_left_MW=interval[0] if interval else 'nan',
                         correction_right_MW=interval[1] if interval else 'nan',
                         source_file=path, pair_rank=i+1 if pair else 'nan',
                         paired_abs_objective_change=pair[0] if pair else 'nan',
                         paired_positive_change=pair[0] if pair and pair[0]>0 else 'nan',
                         paired_cdf_percent=D(100)*(i+1)/len(pairs) if pair else 'nan',
                         pair_t=pair[1] if pair else 'nan', pair_phase=pair[2] if pair else '',
                         pair_seed=pair[3] if pair else 'nan'))
    write_csv('dispatch', rows)
    check_mapped(91, len(records))
    check_mapped(92, sum(len(x[4]['runs']) for x in records))
    check_mapped(96, max(x[0] for x in pairs))
    check_mapped(97, max(x['max_paired_schedule_change'] for x in summary['summary']))
    for key in (94,95): check_mapped(key)
    p1s = [x[4]['best']['x'][0] for x in records]
    record('Dispatch P1 at printed precision', f'{min(p1s)} to {max(p1s)}', MAP['93']['printed'],
           all(number(x).quantize(D('1'))==D(MAP['93']['printed']) for x in p1s), f'{len(p1s)} best feasible records')
    return records, pairs, zero_count


def make_table3():
    checks = read_json('4.4_table3/checks.json')['checks']
    math = read_json('4.1_contact/MATH_CHECKS.json')
    # These are symbolic definitions from paper Table 3, not measured values.
    definitions = json.loads((HERE/'table3_definitions.json').read_text(encoding='utf-8'))
    out = []
    for definition in definitions:
        target = definition['target_key']
        if target=='exponential':
            exponent = Fraction(math['varied_exponents']['m=1,p=2'])
            coefficient = Fraction(math['model_E12_div_sqrt_5_over_3']) * Fraction(9,16)
            leading = rf'\frac{{{coefficient.numerator}\sqrt{{5}}}}{{{coefficient.denominator}}}'
            provenance = '4.1_contact/MATH_CHECKS.json; target derivative check absent'
        else:
            item = next(x for x in checks if x['target']==target)
            m = item['m']
            exponent = Fraction(item['squared_loss_exponent']).limit_denominator()
            lam = Fraction(item['lambda']).limit_denominator()
            kappa = Fraction(item['kappa'])
            sigma_base = (2*m+1)*kappa/lam
            factor = kappa**2/Fraction(4*(m+1)**2)
            power = Fraction(5,2*m)
            if power>1:
                factor *= sigma_base
                power -= 1
            factor_tex = (rf'\frac{{{factor.numerator}}}{{{factor.denominator}}}' if factor.numerator!=1
                          else rf'\frac{{1}}{{{factor.denominator}}}')
            base_tex = rf'{sigma_base.numerator}^{{{power.numerator}/{power.denominator}}}'
            leading = factor_tex + base_tex + rf'\mathcal{{E}}_{{{m},2}}'
            provenance = f'4.4_table3/checks.json target={target}'
            record(f'Table 3 {target} exponent', exponent, definition['exponent'], str(exponent)==definition['exponent'])
        leading += rf't^{{{exponent.numerator}/{exponent.denominator}}}'
        # Equality of exact symbolic forms is checked with rational powers.
        if target=='exponential':
            passed = coefficient == Fraction(definition['coefficient_rational'])
        else:
            expected_factor = Fraction(definition['coefficient_rational'])
            expected_base = Fraction(definition['coefficient_base'])
            expected_power = Fraction(definition['coefficient_power'])
            common = power.denominator*expected_power.denominator
            passed = factor**common*sigma_base**(power*common) == expected_factor**common*expected_base**(expected_power*common)
        record(f'Table 3 {target} leading factor', leading, definition['leading_tex'], passed,
               'Exact rational-power comparison; symbolic target definitions are from the paper')
        out.append(dict(target=definition['target_tex'], curvature=definition['curvature_tex'],
                        leading='$'+definition['leading_tex']+'$', exponent=str(exponent),
                        coefficient_from_archive=leading, source=provenance))
    write_csv('table3', out)
    CHECKS.append(dict(item='Table 3 exponential target derivative check', archive_value='Absent',
                       printed_value='First target in Table 3', result='NOT STORED',
                       detail='The target and curvature are transcribed from the paper; its universal coefficient and exponent are checked from archived arithmetic.'))


def make_angular():
    families = read_json('4.5_table4/paper_comparison_data.json')['families']
    keys = ('cosine','nested','fourfold','twoharmonic')
    table, plot = [], []
    budgets = [x['epsilon'] for x in families[keys[0]]['budgets']]
    for j,budget in enumerate(budgets):
        row = dict(budget=budget)
        for i,key in enumerate(keys):
            family = families[key]
            item = family['budgets'][j]
            assert item['epsilon']==budget
            row[key+'_error_percent'] = item['relative_deviation_percent']
            recomputed = 100*(item['t_pred']/item['t_ref']-1)
            assert abs(recomputed-item['relative_deviation_percent']) < D('1e-12')
        plot.append(row)
        check_mapped(f'A{27+j}', budget)
    for i,key in enumerate(keys):
        family = families[key]
        row = dict(family=family['label'], C_D=math_cell(printed(103+i)))
        for j,item in enumerate(family['budgets']):
            row[f'error_{j}'] = math_cell(printed(107+3*i+j, signed=key=='nested'))
        status = family['qp_budget']['status']
        row['qp_budget_percent'] = math_cell(printed(119+i), status)
        table.append(row)
        expected = 'AlmostSolved' if '\u2020' in MAP[str(119+i)]['printed'] else 'Solved'
        record(f'Table 4 {key} status', status, expected, status==expected)
    write_csv('table4', table)
    write_csv('table4_errors', plot)
    return budgets


def tex_tables():
    parts = [r'% Generated from csv/table1.csv through csv/table4.csv.',
             r'% The overview supplies booktabs, graphicx and the document environment.']
    def table(name, caption, columns, header, note='', small=False):
        rows = read_csv(name)
        parts.extend([r'\begin{table}[!htbp]',r'\centering',r'\caption{'+caption+'}',
                      r'\label{tab:original-'+name+'}',r'\begingroup',
                      r'\small\setlength{\tabcolsep}{4pt}',
                      r'\begin{tabular}{'+('p{6.3cm}ll' if name=='table3' else 'l'+'r'*(len(columns)-1))+'}',
                      r'\toprule',header,r'\midrule'])
        for row in rows:
            parts.append(' & '.join(row[c] for c in columns) + r' \\'+ ('[5pt]' if name=='table3' else ''))
        parts.extend([r'\bottomrule',r'\end{tabular}',r'\endgroup'])
        if note: parts.append(r'\par\smallskip\begin{minipage}{0.97\linewidth}\footnotesize '+note+r'\end{minipage}')
        parts.append(r'\end{table}')
    table('table1',r'Paper Table 1. Predictions and corrected quadratic-program discrepancies.',
          list(read_csv('table1')[0]),
          r'$t$ & $Kt^{9/2}$ & $E_{\rm ref}$ & Law (\%) & \multicolumn{3}{c}{Quadratic-program discrepancy (\%)}\\'+ '\n'+
          r'\cmidrule(lr){5-7} &&&&1025 nodes&2049 nodes&4097 nodes\\',
          r'Losses are unnormalized integrals over $[10,75]$ megawatts. The law column is $100(Kt^{9/2}/E_{\rm ref}-1)$; the last three columns include the convexity correction. A dagger means \texttt{AlmostSolved}; the other entries are \texttt{Solved}.')
    table('table2',r'Paper Table 2. Original median time for 96 queries, in milliseconds.',
          list(read_csv('table2')[0]), r'Method & Preparation & Queries & Total\\',
          r'Each column is its own median over three runs; preparation and query medians need not add to the total median.')
    table('table3',r'Paper Table 3. Squared-loss laws for ordinary convex fits.',
          ['target','curvature','leading'],r'Target $f_t(x)$ and domain & $q_t(x)$ near zero & Leading $E_2(t)$\\',
          r"Target definitions and curvature expressions are transcribed from paper Table 3. The archive supports the polynomial and hyperbolic-cosine contact checks and the three leading factors and exponents; it has no separate derivative check for the first target. The symbol $\mathcal E_{m,2}$ denotes the paper's normalized model loss.")
    table('table4',r'Paper Table 4. Angular budget predictions and fitted loss.',
          list(read_csv('table4')[0]),
          r'Family & $C_D$ & \multicolumn{3}{c}{Parameter error (\%) at budget} & Fit / budget (\%)\\'+ '\n'+
          r'\cmidrule(lr){3-5}&&$10^{-6}$&$10^{-8}$&$10^{-10}$&at $10^{-8}$\\',
          r'Parameter error is $100(t_{\rm pred}/t_{\rm ref}-1)$. The last column is $100E_{\rm QP}/10^{-8}$ at the predicted parameter; a dagger means \texttt{AlmostSolved}, otherwise \texttt{Solved}.')
    (HERE/'tables.tex').write_text('\n'.join(parts)+'\n',encoding='utf-8')


def write_macros(ts, nodes, ref, slope, count, budget, disagreements, records, pairs, zeros, budgets):
    values = {
        'ContactPower': number(ref['P_star']), 'ContactRho':number(ref['rho_star']),
        'ErrorSlope':slope, 'LossBudget':budget, 'ScreeningCount':count,
        'DisagreementT':format(disagreements[0]['t'], '.10f'),
        'DispatchRecords':len(records), 'DispatchPairs':len(pairs), 'DispatchZeros':zeros,
        'DispatchPositive':len(pairs)-zeros,
        'DispatchMaximum':max(x[0] for x in pairs),
        'PowerLower':ref['domain_MW'][0], 'PowerUpper':ref['domain_MW'][1],
        'ScreeningMin':min(min(x['predicted_loss'],x['fitted_loss']) for x in read_screening_decimal()),
        'ScreeningMax':max(max(x['predicted_loss'],x['fitted_loss']) for x in read_screening_decimal()),
    }
    for i,t in enumerate(ts): values[f'Displacement{chr(65+i)}']=t
    # Zoom bounds are display limits, computed from the nearest query on each side.
    screen = read_screening_decimal()
    below = max((x['predicted_loss'] for x in screen if x['fitted_loss']<budget))
    above = min((x['fitted_loss'] for x in screen if x['predicted_loss']>budget))
    span = above-below
    values['ScreeningZoomMin']=below-span/4
    values['ScreeningZoomMax']=above+span/4
    text = '% Generated display values from archive fields.\n'
    text += '\n'.join('\\newcommand{\\'+key+'}{'+str(val)+'}' for key,val in values.items())+'\n'
    (HERE/'figure_values.tex').write_text(text,encoding='utf-8')


def read_screening_decimal():
    return [{k:number(v) for k,v in x.items() if k in ('predicted_loss','fitted_loss')}
            for x in read_csv('screening')]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extract-only',action='store_true',help='Verify and extract the archive, then stop')
    parser.add_argument('--extract',action='store_true',help='Refresh the extracted copy from the archive')
    args=parser.parse_args()
    digest,count=extract_archive(args.extract)
    print(f'Archive SHA-256 {digest}; {count} files verified')
    if args.extract_only:return
    CSV_DIR.mkdir(parents=True,exist_ok=True)
    MAP.update({str(x['id']):x for x in json.loads((DATA/'NUMBER_MAP.json').read_text(encoding='utf-8'))})
    with localcontext() as ctx:
        ctx.prec=90
        grids=make_figure1()
        ts,nodes,ref,slope=make_interval()
        queries,budget,disagreements=make_timing_screening()
        records,pairs,zeros=make_dispatch()
        make_table3()
        budgets=make_angular()
        for key in (0,1,4,5,8,9):check_mapped(key)
        tex_tables()
        write_macros(ts,nodes,ref,slope,queries,budget,disagreements,records,pairs,zeros,budgets)
    write_csv('value_checks',CHECKS)
    lines=['# Original-data value checks','',
           'PASS compares archive values at the printed precision or checks exact source coordinates. NOT STORED identifies a missing archive field.','',
           '| Item | Archive value | Printed value or source expectation | Result |','|---|---|---|---|']
    for row in CHECKS:
        lines.append('| '+' | '.join(row[k] for k in ('item','archive_value','printed_value','result'))+' |')
    lines+=['','All plotted observations are copied from the archive or derived by the formulas recorded in SOURCE_MANIFEST.json.',
            'Table 3 target definitions are paper text; its missing exponential-target derivative check is identified above.',
            'Timing comparisons preserve the original binary64 seconds-to-milliseconds conversion: the decimal ties 0.5135 and 33.0165 display as 0.513 and 33.017 milliseconds, respectively.',
            'The optional screening band is omitted because the allowance is not a stored run field.',
            'Table 4 uses the archived and printed budgets 1e-6, 1e-8 and 1e-10; no 1e-4 row is supplied.']
    (HERE/'VALUE_CHECKS.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')
    manifest=dict(archive_sha256=digest,archive_files=count,sources=SOURCES,
                  source_columns={
                      'figure1.csv':'figure1/target_curves.csv and curvature_zoom_curves.csv; prefixed column names retain original field names',
                      'table1_predictions.csv':'4.1_predictions/predictions-before-fitting.json#/rows/0..5/{t,predicted_integrated_loss}; 4.2_table1/reference_60digit/reference-results.json#/rows/0..5/reference_integrated_loss',
                      'table1_error.csv':'4.2_table1/reference_60digit/reference-results.json#/rows/0..5/{t,prediction_relative_percent}; guide slope from /rows/2/prediction_relative_percent rounded to three decimals',
                      'qp_refinement.csv':'4.2_table1/qp_refinement/{refinement,refinement-followup}.json#/results/*/{t,n,reference_difference_percent,status}; t0 through t5 follow the six Table 1 displacements',
                      'timing.csv':'4.3_timing_screening/summary.json#/timing/*/{count,method,total_wall_seconds/median}; seconds converted to milliseconds',
                      'screening.csv':'4.3_timing_screening/timing-queries.json#/*/{method,repetition,count,index,t,loss}; budget from 4.1_contact/FINAL_MATH_CHECKS.json#/rmse_budget_to_integral',
                      'dispatch.csv':'source_file column identifies each record; /best/x/0 gives power; 4.3_dispatch/dispatch-summary.json#/summary/*/projection_interval gives intervals; /summary/*/paired/*/dJ gives paired changes, joined by t, phase and seed',
                      'table4_errors.csv':'4.5_table4/paper_comparison_data.json#/families/*/budgets/*/{epsilon,relative_deviation_percent}',
                      'table1.csv through table4.csv':'Printed cell formatting comes from the corresponding plot observations and NUMBER_MAP precision; table3_definitions.json contains symbolic paper text, separately checked against archived arithmetic',
                  },
                  transformations={
                      'figure1':'261 objective rows and 361 curvature rows aligned by row index in separate column groups; nan pads the shorter group; all original coordinates retained',
                      'table1_predictions':'First six pre-fit losses and 60-digit reference losses; seventh demonstration-budget row excluded by paper design',
                      'table1_error':'Archived signed percentage error; linear guide uses the t=1 error rounded to three decimals, matching map A9',
                      'qp_refinement':'Corrected percentages with original solver statuses; nan denotes absent combinations, including five missing 8193-node cases',
                      'timing':'Seconds multiplied by 1000; independently recomputed medians of three trial records; table formatting uses the original binary64 conversion, including the 0.5135 and 33.0165 millisecond rounding ties',
                      'screening':'96 law/patch query pairs from repetition 0 joined by index; budget from contact record; disagreements from threshold comparisons; optional allowance absent',
                      'dispatch':'108 best-feasible record powers sorted by t, phase, seed, variant; correction intervals from dispatch summary; empirical distribution of 54 absolute summary paired dJ values; 23 zeros retained in CSV and accounted for in the cumulative distribution, excluded from the log axis',
                      'table3':'Paper-sourced symbolic target definitions; exact exponents and rational-power coefficients checked from archived arithmetic; no first-target derivative record',
                      'table4_errors':'All four families at the three archived budgets; signed error as 100*(t_pred/t_ref-1)',
                  },csv_files={p.name:sha(p.read_bytes()) for p in sorted(CSV_DIR.glob('*.csv'))},
                  checks={status:sum(x['result']==status for x in CHECKS) for status in ('PASS','FAIL','NOT STORED')})
    (HERE/'SOURCE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
    print('\n| Check | Archive value | Printed value | Result |\n|---|---|---|---|')
    for row in CHECKS:
        print('| '+' | '.join(row[k] for k in ('item','archive_value','printed_value','result'))+' |')
    print('\nCounts',manifest['checks'])
    if any(x['result']=='FAIL' for x in CHECKS):raise SystemExit(1)


if __name__=='__main__':main()
