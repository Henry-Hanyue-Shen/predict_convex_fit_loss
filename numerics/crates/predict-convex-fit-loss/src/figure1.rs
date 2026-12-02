//! Figure 1 data on the manuscript's original power and curvature grids.
use crate::{io, model};
use anyhow::Result;
use serde_json::json;
pub fn run() -> Result<()> {
    let critical = model::critical()?;
    let rho = critical.rho_star;
    let target:Vec<_>=(0..261).map(|i| {let p=10.0+i as f64*0.25;
        json!({"P_MW":p,"C":model::cost(p),"R":model::emission(p),
            "f_t0":model::target(p,rho),"f_t2":model::target(p,rho-2.0),"f_t8":model::target(p,rho-8.0),
            "q_t0":model::q(p,rho),"q_t2":model::q(p,rho-2.0),"q_t8":model::q(p,rho-8.0)})
    }).collect();
    let curvature:Vec<_>=(0..361).map(|i| {let p=25.0+i as f64*0.125;
        json!({"P_MW":p,"q_t0":model::q(p,rho),"q_t2":model::q(p,rho-2.0),"q_t8":model::q(p,rho-8.0)})
    }).collect();
    io::write_output("figure1", "target_curves", &json!(target))?;
    io::write_output("figure1", "curvature_zoom_curves", &json!(curvature))?;
    io::write_output(
        "figure1",
        "metadata",
        &json!({"critical":critical,"target_nodes":261,"target_domain":[10,75],"target_step":0.25,
        "curvature_nodes":361,"curvature_domain":[25,70],"curvature_step":0.125,"displacements":[0,2,8]}),
    )
}
