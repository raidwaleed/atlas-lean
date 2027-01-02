# Well-posedness of the brassinosteroid signalling model

Let $F$ be the vector field of the [brassinosteroid signalling model](brassinosteroid-signalling-model.md), with state $x=(b,k,z)$ and any parameters allowed there, and let

$$M=[0,1+\beta_k\kappa]\times[0,1]\times[0,1].$$

A *solution* is a function $x:\mathbb{R}\to\mathbb{R}^3$ that has the derivative $F(x(t))$ at every time $t\ge0$; the derivative is two-sided, also at $t=0$.

For every initial value $x_0\in M$ there is a solution $x$ with $x(0)=x_0$. It is $C^1$ on $[0,\infty)$, and $x(t)\in M$ for all $t\ge0$. Every solution $y$ with $y(0)=x_0$ satisfies $y(t)=x(t)$ for all $t\ge0$. In particular, $M$ is positively invariant.

See [Forward solution of an autonomous ODE](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md) for this notion of solution, and [Steady states of the brassinosteroid signalling model](steady-states-of-the-brassinosteroid-signalling-model.md) for the zeros of $F$ in $M$.

## Proof sketch

On each face of $M$ the field does not point out of $M$. At $b=0$ the $b$-component is $\beta_k(\kappa-1+k)k+1/(1+(\theta_bz)^{h_b})\ge0$. At $b=1+\beta_k\kappa$ it is at most $0$, since $\beta_k(\kappa-1+k)k\le\beta_k\kappa$, $-\beta_b(1-k)b\le0$ and $1/(1+(\theta_bz)^{h_b})\le1$. At $k=0$ the $k$-component is $\beta_bb/\epsilon\ge0$, and at $k=1$ it is $-\beta_k\kappa/\epsilon\le0$. At $z=0$ the $z$-component is $\delta_zk\ge0$, and at $z=1$ it is $-\rho_z/(1+(\theta_zk)^{h_z})\le0$.

For a small margin both denominators stay positive on a compact box that contains $M$ in its interior, so $F$ is $C^1$ and Lipschitz there. A solution that stays in $M$ exists by [Forward solutions in an inward-pointing coordinate box](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions-of-autonomous-systems/exists-forward-solution-in-icc.md). Its derivative $F(x(t))$ is continuous on $[0,\infty)$. If another solution $y$ agrees with $x$ at a time $s\ge0$, then both stay in the larger box for a short time after $s$, and they agree there by uniqueness for Lipschitz fields. For every $t\ge0$, the set of times in $[0,t]$ at which $y$ and $x$ agree is closed, contains $0$, and contains with each time $s<t$ all times shortly after $s$, so it is all of $[0,t]$.

## Sources

- Henry R. Allen, Mariya Ptashnyk, "Mathematical modelling and analysis of the brassinosteroid and gibberellin signalling pathways and their interactions", Journal of Theoretical Biology 432 (2017), 109–131, <https://doi.org/10.1016/j.jtbi.2017.08.013>. Published version of arXiv:1703.07584, cited next; locators there refer to the arXiv version.
- Henry R. Allen, Mariya Ptashnyk, "Mathematical Modelling and Analysis of the Brassinosteroid and Gibberellin Signalling Pathways and their Interactions", arXiv:1703.07584 (2017): Theorem 1 (well-posedness, Appendix 2.1). <https://doi.org/10.48550/arXiv.1703.07584>
