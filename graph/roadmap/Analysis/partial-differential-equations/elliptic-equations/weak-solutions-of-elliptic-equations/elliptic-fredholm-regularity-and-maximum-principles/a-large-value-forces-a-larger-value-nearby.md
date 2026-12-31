# A large value of a nonnegative solution forces a larger value nearby

Let $n\ge1$, $\theta>0$ and $\Lambda\ge\theta$, and let $\varepsilon$ and $C$ be the constants of the page on [superlevel sets of nonnegative supersolutions](dyadic-iteration-of-the-low-set-fraction.md). There are numbers $\eta\in(0,1)$, $A>0$ and $\rho_0\in(0,1]$ that depend only on $n,\theta$ and $\Lambda$ with the following property.

Let $G$, $L$ and $u$ be as on the page on [measure estimates on small balls](measure-estimates-for-a-solution-on-small-balls.md): $u\in W^{2,n}(G)$ is continuous and nonnegative with $Lu=0$. Let $\overline{B_\rho(z)}\subset G$ and suppose that

$$
|\{x\in B_\rho(z):u(x)>t\}|\le C\,t^{-\varepsilon}\rho^n\qquad\text{for all }t>0 .
$$

Let $M=u(x_0)>0$, and suppose that $s=A\,M^{-\varepsilon/n}\rho$ satisfies $s\le\rho_0$ and $\overline{B_{8s}(x_0)}\subset B_\rho(z)$. Then there is a point $x_1\in\overline{B_{8s}(x_0)}$ with $u(x_1)\ge(1+\eta)M$.

## Depends on

- [Measure estimates for a nonnegative solution and its distance to an upper bound on small balls](measure-estimates-for-a-solution-on-small-balls.md), for the setting
- [Dyadic iteration of the low-set fraction](dyadic-iteration-of-the-low-set-fraction.md), for the constants

## Proof depends on

- [Measure estimates for a nonnegative solution and its distance to an upper bound on small balls](measure-estimates-for-a-solution-on-small-balls.md), item 2

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Section 9.8 (not read; unverified): background, for the Harnack inequality in nondivergence form.
- The statement in this form and its proof are derived here.
