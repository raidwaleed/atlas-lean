# A feasible-input criterion for mixed forward–backward error

Let $X$ and $Y$ be real [normed vector spaces](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md),
with distance $d(u,v)=\lVert u-v\rVert$ in each space. Let $D \subseteq X$ and let
$f,\hat f : D \to Y$ be the target and computed maps, respectively. Fix $x \in D$ and
nonnegative real tolerances $\varepsilon,\eta$.

The computed value $\hat f(x)$ has *mixed forward–backward error at most
$(\varepsilon,\eta)$* if there are input and output increments $h \in X$ and $k \in Y$ with

$$
x+h \in D, \qquad \hat f(x)+k=f(x+h), \qquad
\lVert k\rVert \le \varepsilon\lVert f(x)\rVert, \qquad
\lVert h\rVert \le \eta\lVert x\rVert.
$$

This bound holds if and only if some input $z \in D$ satisfies both inequalities

$$
d(z,x) \le \eta\lVert x\rVert, \qquad
d(f(z),\hat f(x)) \le \varepsilon\lVert f(x)\rVert.
$$

The output scale is the norm of the exact value at the original input. If $x=0$ then
every admissible $h$ is zero, and if $f(x)=0$ then every admissible $k$ is zero.
For $D \subseteq \mathbb R$ and real-valued maps, the norms are absolute values and the
two distances are $|z-x|$ and $|f(z)-\hat f(x)|$.

## Remarks

The source's claims beyond the statement above. In the terminology attributed to Lim,
numerical stability requires the mixed error bound with small $\varepsilon$ and $\eta$
at every input. See Lecture 14, Section 5, equation (5.1), p. 6 (not read; unverified).

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Distance as the norm of a group difference](../../../../Analysis/normed-groups-and-fields/the-norm-gives-the-group-distance/distance-as-the-norm-of-a-group-difference.md), in additive notation

## Sources

- The feasible-input criterion and the consequences for zero input or output are derived here.

- L.-H. Lim, STAT 309: Mathematical Computations I, Fall 2018, Lecture 14, Section 5 (backward stability and numerical stability), equation (5.1), pp. 5–6 (not read; unverified), for the normed-space convention. <http://www.stat.uchicago.edu/~lekheng/courses/309f18/notes/lect14.pdf>

- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, §1.5, equation (1.2), p. 7 (not read; unverified), for the scalar convention.
