# The zero-tolerance faces of mixed error

Let $X$ and $Y$ be real normed vector spaces, $D \subseteq X$, and $f,\hat f : D \to Y$
the target and computed maps. Write $d(u,v)=\lVert u-v\rVert$ in either space.
Fix $x \in D$ and nonnegative real numbers $\varepsilon,\eta$. Write $M(\varepsilon,\eta)$
for the [mixed forward–backward error bound](a-feasible-input-criterion-for-mixed-forwardbackward-error.md)
at $x$: there are increments $h \in X$ and $k \in Y$ such that $x+h \in D$,
$\hat f(x)+k=f(x+h)$, $\lVert k\rVert \le \varepsilon\lVert f(x)\rVert$, and
$\lVert h\rVert \le \eta\lVert x\rVert$.

With zero output tolerance the bound is equivalent to an exact evaluation at a nearby input:

$$
M(0,\eta) \quad\Longleftrightarrow\quad
\exists z \in D,\quad d(z,x) \le \eta\lVert x\rVert \quad\text{and}\quad f(z)=\hat f(x).
$$

Such a witness need not be unique. It bounds the [absolute backward error](forward-error-backward-error-and-conditioning-interface.md)
by $\eta\lVert x\rVert$. The condition requires a witness, not just a bound on the infimum
of the perturbation norms.

With zero input tolerance the bound is equivalent to a bound on the absolute forward error:

$$
M(\varepsilon,0) \quad\Longleftrightarrow\quad
d(\hat f(x),f(x)) \le \varepsilon\lVert f(x)\rVert.
$$

With both tolerances zero, $M(0,0)$ holds exactly when $\hat f(x)=f(x)$.
These equivalences also hold when $x=0$ or $f(x)=0$.

## Depends on

- [A feasible-input criterion for mixed forward–backward error](a-feasible-input-criterion-for-mixed-forwardbackward-error.md)
- [Forward error, backward error and conditioning interface](forward-error-backward-error-and-conditioning-interface.md)

## Proof depends on

- [Separation by a finite real distance](../../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Triangle inequality for pseudometric distance](../../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Sources

- The zero-tolerance equivalences and the backward error bound are derived here.

- L.-H. Lim, STAT 309: Mathematical Computations I, Fall 2018, Lecture 14, Section 5 (backward stability and numerical stability), equation (5.1), pp. 5–6 (not read; unverified), for the normed-space convention. <http://www.stat.uchicago.edu/~lekheng/courses/309f18/notes/lect14.pdf>

- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, §1.5, equation (1.2), p. 7 (not read; unverified), for the scalar convention.
