param()

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest

# Run from any directory. PDF and PNG files stay beside the sources.
Push-Location -LiteralPath $PSScriptRoot
try {
    foreach ($program in @('pdflatex', 'pdftoppm')) {
        if (-not (Get-Command $program -ErrorAction SilentlyContinue)) {
            throw "Required program is not on PATH: $program"
        }
    }
    if (-not (Test-Path -LiteralPath 'csv/table1_predictions.csv')) {
        throw 'Generate the CSV files with python data/figures/make_figure_data.py from the repository root.'
    }

    $figures = @(Get-ChildItem -LiteralPath . -Filter 'fig_*.tex' -File | Sort-Object Name)
    if ($figures.Count -ne 8) {
        throw "Expected eight figure sources; found $($figures.Count)."
    }
    foreach ($source in $figures) {
        for ($pass = 1; $pass -le 2; $pass++) {
            & pdflatex -interaction=nonstopmode -halt-on-error -file-line-error $source.Name
            if ($LASTEXITCODE -ne 0) { throw "pdflatex failed for $($source.Name), pass $pass." }
        }
    }
    for ($pass = 1; $pass -le 2; $pass++) {
        & pdflatex -interaction=nonstopmode -halt-on-error -file-line-error 'DATA_OVERVIEW.tex'
        if ($LASTEXITCODE -ne 0) { throw "pdflatex failed for DATA_OVERVIEW.tex, pass $pass." }
    }
    foreach ($source in $figures) {
        & pdftoppm -png -r 150 -singlefile ($source.BaseName + '.pdf') $source.BaseName
        if ($LASTEXITCODE -ne 0) { throw "PNG conversion failed for $($source.BaseName)." }
    }
    Write-Host 'Built eight figure PDFs, eight 150 dpi PNGs and DATA_OVERVIEW.pdf.'
}
finally {
    Pop-Location
}
