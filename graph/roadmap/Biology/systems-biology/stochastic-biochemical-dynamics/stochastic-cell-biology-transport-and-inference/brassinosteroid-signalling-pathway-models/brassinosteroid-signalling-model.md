# Brassinosteroid signalling model

The parameters are real numbers $\beta_k,\beta_b,\theta_b,\epsilon,\delta_z,\rho_z,\theta_z>0$ and $\kappa\ge1$, and natural numbers $h_b,h_z\ge0$, the Hill exponents. The *brassinosteroid signalling model* is the differential equation $\dot x=F(x)$ for the state $x=(b,k,z)\in\mathbb{R}^3$, where the vector field $F$ is given by the right-hand sides of

$$\begin{aligned} \frac{db}{dt}&=\beta_k(\kappa-1+k)k-\beta_b(1-k)b+\frac{1}{1+(\theta_bz)^{h_b}}-b,\\ \frac{dk}{dt}&=\frac1\epsilon\Big(\beta_b(1-k)b-\beta_k(\kappa-1+k)k\Big),\\ \frac{dz}{dt}&=\delta_z(1-z)k-\rho_z\frac{z}{1+(\theta_zk)^{h_z}}. \end{aligned}$$

A power with exponent $0$ is $1$, and a quotient with denominator $0$ is read as $0$. For $k,z\ge0$ both denominators are at least $1$.

See [Well-posedness of the brassinosteroid signalling model](well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md) for solutions, [Steady states of the brassinosteroid signalling model](steady-states-of-the-brassinosteroid-signalling-model.md) for the zeros of $F$ in a box, and [Linearization of the brassinosteroid signalling model at a steady state](linearization-of-the-brassinosteroid-signalling-model-at-a-steady-state.md) for the Jacobian matrix.

## Remarks

The source's claims beyond the statement above. The plant hormone brassinosteroid (BR) binds the receptor BRI1 and displaces the inhibitor BKI1; free BKI1 promotes dephosphorylation of the transcription factor BZR, and dephosphorylated BZR represses BR biosynthesis. The totals of BKI1, BRI1 and BZR are conserved. In nondimensional form, for $b\ge0$ and $k,z\in[0,1]$, $b$ is the level of BR, $k$ is free BKI1 as a fraction of its total, $z$ is dephosphorylated BZR as a fraction of its total, and $\kappa$ is the ratio of the receptor total to the BKI1 total. The term $\beta_k(\kappa-1+k)k$ is release of BR when BKI1 rebinds the receptor, $\beta_b(1-k)b$ is BR binding, and $1/(1+(\theta_bz)^{h_b})$ is BR synthesis. For $h_b\ge1$ it decreases in $z$, so BZR represses BR synthesis, and the negative feedback loop from BR through free BKI1 and dephosphorylated BZR to repressed BR synthesis is of the classical Goodwin type. For $h_b=0$ it is the constant $1/2$, and this loop is absent. An extension with partial differential equations for BR diffusion in the cytoplasm and with receptor kinetics on the membrane, and a model of crosstalk with gibberellin signalling through the interaction of DELLA and BZR, are also formulated in the source.

## Sources

- Henry R. Allen, Mariya Ptashnyk, "Mathematical modelling and analysis of the brassinosteroid and gibberellin signalling pathways and their interactions", Journal of Theoretical Biology 432 (2017), 109–131, <https://doi.org/10.1016/j.jtbi.2017.08.013>. Published version of arXiv:1703.07584, cited next; locators there refer to the arXiv version.
- Henry R. Allen, Mariya Ptashnyk, "Mathematical Modelling and Analysis of the Brassinosteroid and Gibberellin Signalling Pathways and their Interactions", arXiv:1703.07584 (2017): reduced model (Section 3) and its nondimensional form (Section 4), Sections 5–6 (spatial and crosstalk models). <https://doi.org/10.48550/arXiv.1703.07584>
