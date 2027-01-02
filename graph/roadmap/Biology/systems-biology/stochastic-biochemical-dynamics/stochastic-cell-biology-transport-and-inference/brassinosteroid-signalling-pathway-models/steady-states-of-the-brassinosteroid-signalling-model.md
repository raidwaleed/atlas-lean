# Steady states of the brassinosteroid signalling model

Let $F$ be the vector field of the [brassinosteroid signalling model](brassinosteroid-signalling-model.md), with state $x=(b,k,z)$ and any parameters allowed there, and let

$$M=[0,1+\beta_k\kappa]\times[0,1]\times[0,1].$$

For every choice of the parameters there is exactly one steady state $x^*=(b^*,k^*,z^*)$ in $M$, that is, exactly one $x^*\in M$ with $F(x^*)=0$.

See [Linearization of the brassinosteroid signalling model at a steady state](linearization-of-the-brassinosteroid-signalling-model-at-a-steady-state.md) for its stability, and [Well-posedness of the brassinosteroid signalling model](well-posedness-unique-steady-state-and-hopf-bifurcation-of-the-br-signalling-model.md) for the solutions that start in $M$.

## Proof sketch

Let $(b,k,z)\in M$ be a steady state. The $k$-equation gives $\beta_b(1-k)b=\beta_k(\kappa-1+k)k$. At $k=1$ the two sides would be $0$ and $\beta_k\kappa>0$, so $k<1$. The $b$-equation then reduces to $b=1/(1+(\theta_bz)^{h_b})$, and the $z$-equation gives $z=Z(k)$ with

$$Z(k)=\frac{\delta_zk}{\delta_zk+\rho_z/(1+(\theta_zk)^{h_z})}\in[0,1].$$

*Uniqueness.* Let $k<k'$ belong to two steady states $(b,k,z)$ and $(b',k',z')$ in $M$. The binding balance $b=\beta_k(\kappa-1+k)k/(\beta_b(1-k))$ increases strictly with $k$ on $[0,1)$, so $b<b'$. The function $Z$ is increasing on $[0,1]$, so $z\le z'$, and then $b=1/(1+(\theta_bz)^{h_b})\ge1/(1+(\theta_bz')^{h_b})=b'$, a contradiction. So $k$ is the same for all steady states in $M$, and it determines $z=Z(k)$ and then $b$.

*Existence.* The function

$$G(k)=\beta_k(\kappa-1+k)k-\frac{\beta_b(1-k)}{1+(\theta_bZ(k))^{h_b}}$$

is continuous on $[0,1]$, with $G(0)<0$ and $G(1)=\beta_k\kappa>0$, so it has a zero $k\in(0,1)$. With $z=Z(k)$ and $b=1/(1+(\theta_bz)^{h_b})\le1$, the point $(b,k,z)$ lies in $M$ and is a steady state.

## Sources

- Henry R. Allen, Mariya Ptashnyk, "Mathematical modelling and analysis of the brassinosteroid and gibberellin signalling pathways and their interactions", Journal of Theoretical Biology 432 (2017), 109–131, <https://doi.org/10.1016/j.jtbi.2017.08.013>. Published version of arXiv:1703.07584, cited next; locators there refer to the arXiv version.
- Henry R. Allen, Mariya Ptashnyk, "Mathematical Modelling and Analysis of the Brassinosteroid and Gibberellin Signalling Pathways and their Interactions", arXiv:1703.07584 (2017): Theorem 2 (unique steady state, Appendix 2.2). <https://doi.org/10.48550/arXiv.1703.07584>
