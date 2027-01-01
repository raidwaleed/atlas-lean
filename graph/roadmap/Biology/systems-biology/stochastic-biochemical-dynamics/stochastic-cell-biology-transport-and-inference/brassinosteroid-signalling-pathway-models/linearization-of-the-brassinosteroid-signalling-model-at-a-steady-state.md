# Linearization of the brassinosteroid signalling model at a steady state

Let $F$ be the vector field of the [brassinosteroid signalling model](brassinosteroid-signalling-model.md), with state $x=(b,k,z)$ and any parameters allowed there, and let

$$M=[0,1+\beta_k\kappa]\times[0,1]\times[0,1].$$

Let $x^*\in M$ be a steady state, $F(x^*)=0$, and let $J$ be the Jacobian matrix of $F$ at $x^*$. A *solution* is a function $x:\mathbb{R}\to\mathbb{R}^3$ that has the derivative $F(x(t))$ at every time $t\ge0$ (a two-sided derivative, also at $t=0$), and $\lVert\cdot\rVert$ is the maximum norm on $\mathbb{R}^3$. The characteristic polynomial of $J$ is a cubic with real coefficients,

$$\det(\lambda I-J)=\lambda^3+a_2\lambda^2+a_1\lambda+a_0,$$

and the following hold.

1. The steady state $x^*$ is linearly stable, that is, all complex eigenvalues of $J$ have negative real part, if and only if the Routh–Hurwitz conditions $a_2>0$, $a_0>0$ and $a_2a_1-a_0>0$ hold.
2. If these three conditions hold, then $x^*$ is locally asymptotically stable in the following exponential form. There are $\delta,C,\alpha>0$ such that for every $x_0\in\mathbb{R}^3$ with $\lVert x_0-x^*\rVert<\delta$ there is a solution $x$ with $x(0)=x_0$, and every such solution satisfies

    $$\lVert x(t)-x^*\rVert\le Ce^{-\alpha t}\lVert x_0-x^*\rVert\qquad\text{for all }t\ge0.$$

3. If $a_2>0$, $a_0>0$ and $a_2a_1=a_0$, then $a_1>0$, and $i\sqrt{a_1}$ and $-i\sqrt{a_1}$ are eigenvalues of $J$.

See [Steady states of the brassinosteroid signalling model](steady-states-of-the-brassinosteroid-signalling-model.md) for the existence and uniqueness of $x^*$, and [Forward solution of an autonomous ODE](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md) for this notion of solution.

## Remarks

The source's claims beyond the statement above. The source reports a numerical computation, without a proof: for one parameter set (its Table 1 with $\theta_z=41.2$), when the BZR phosphorylation parameters $\delta_z$ and $\rho_z$ vary, $a_2a_1-a_0$ changes sign, with a Hopf bifurcation to oscillations for relatively large $\delta_z$ and $\rho_z$ (fast cycling of BZR phosphorylation). For the fitted wild-type parameters the source finds a stable steady state, consistent with BR homeostasis.

This paragraph is not part of the formal statement. At a steady state in $M$ the numbers $a_2$ and $a_0$ are always positive, since both are sums of nonnegative terms and a positive one; so on $a_2a_1=a_0$ the linearization always has the purely imaginary pair of item 3. In the case of item 3 no eigenvalue of $J$ has positive real part, and the linearization alone does not decide whether $x^*$ is stable. By item 2 the three conditions are sufficient for local asymptotic stability; item 1 is about linear stability and does not say that they are necessary for local asymptotic stability.

## Proof sketch

Item 1 is the [Routh–Hurwitz test for a real 3 × 3 matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/is-hurwitz-iff-charpoly-coeff-fin-three.md) for $J$. Since $k^*,z^*\ge0$, the field $F$ is $C^1$ near $x^*$, and item 2 follows from item 1 and [Lyapunov's indirect method with existence of solutions](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md). In item 3, $a_2a_1=a_0>0$ and $a_2>0$ give $a_1>0$, and the characteristic polynomial is $(\lambda+a_2)(\lambda^2+a_1)$.

## Sources

- Henry R. Allen, Mariya Ptashnyk, "Mathematical modelling and analysis of the brassinosteroid and gibberellin signalling pathways and their interactions", Journal of Theoretical Biology 432 (2017), 109–131, <https://doi.org/10.1016/j.jtbi.2017.08.013>. Published version of arXiv:1703.07584, cited next; locators there refer to the arXiv version.
- Henry R. Allen, Mariya Ptashnyk, "Mathematical Modelling and Analysis of the Brassinosteroid and Gibberellin Signalling Pathways and their Interactions", arXiv:1703.07584 (2017): Theorem 3 and Section 4.1 (linearized stability and Hopf bifurcation). <https://doi.org/10.48550/arXiv.1703.07584>
