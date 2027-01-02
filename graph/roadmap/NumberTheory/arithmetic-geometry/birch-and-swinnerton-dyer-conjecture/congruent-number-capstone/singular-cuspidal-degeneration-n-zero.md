# The nonsingular points of the cuspidal cubic y^2 = x^3 over a field K form the group (K, +)

Let $K$ be a field of any characteristic, and let $E_0 \colon y^2 = x^3$ be the Weierstrass cubic over $K$ with $a_1 = a_2 = a_3 = a_4 = a_6 = 0$ and point at infinity $O$. Its nonsingular points $E_0^{\mathrm{ns}}(K)$ are $O$ and the affine points $(x, y) \in K^2$ with $y^2 = x^3$ at which the partial derivatives $-3x^2$ and $2y$ of $y^2 - x^3$ do not both vanish, that is, the points of $E_0(K)$ other than $(0, 0)$; at each of them $y \ne 0$. With the chord-and-tangent law and identity $O$, $E_0^{\mathrm{ns}}(K)$ is an abelian group, and the map

$$
\varphi \colon E_0^{\mathrm{ns}}(K) \to (K, +), \qquad \varphi(O) = 0, \quad \varphi(x, y) = \frac{x}{y},
$$

is a group isomorphism, with inverse $\varphi^{-1}(0) = O$ and $\varphi^{-1}(t) = (t^{-2}, t^{-3})$ for $t \ne 0$.

## Proof sketch

For $F(x, y) = y^2 - x^3$, the partial derivatives $\partial_x F = -3x^2$ and $\partial_y F = 2y$ vanish simultaneously on $E_0$ precisely at $(0, 0)$, confirming that $(0, 0)$ is the unique singular point and that $\Delta(E_0) = 0$. On $E_0^{\mathrm{ns}}(K)$, any point $(x, y) \ne O$ has $y \ne 0$ (since $y = 0$ forces $x = 0$), so $t = x/y \in K^\times$ is well defined and satisfies $x = t^{-2}$, $y = t^{-3}$, giving, with $O\mapsto 0$, a bijection with $K$. Three nonzero parameters $t_1, t_2, t_3 \in K^\times$ give collinear points $(t_i^{-2}, t_i^{-3})$ if and only if the Vandermonde-type determinant vanishes, which factors as

$$
\det \begin{pmatrix} t_1^{-2} & t_1^{-3} & 1 \\ t_2^{-2} & t_2^{-3} & 1 \\ t_3^{-2} & t_3^{-3} & 1 \end{pmatrix} = -\frac{(t_1 - t_2)(t_2 - t_3)(t_3 - t_1)(t_1 + t_2 + t_3)}{(t_1 t_2 t_3)^3} = 0.
$$

Thus three distinct nonsingular points are collinear if and only if $t_1 + t_2 + t_3 = 0$, and the condition extends to tangencies and $O$: in the chart $Y=1$ the parametrization is $(X,Z)=(t,t^3)$, including $O$ at $t=0$, and a secant or tangent $Z=aX+b$ cuts out $t^3-at-b=0$ with roots counted with multiplicity; since negation $(x, y) \mapsto (x, -y)$ sends $t \mapsto -t$, $\varphi$ is a group isomorphism $E_0^{\mathrm{ns}}(K) \cong (K, +)$.

## Remarks

The group $(\mathbb{Q}, +)$ is not finitely generated, because every finitely generated subgroup of $\mathbb{Q}$ is contained in $\frac{1}{M}\mathbb{Z}$ for a common denominator $M \ge 1$, whereas $\mathbb{Q}$ has arbitrarily large prime denominators.

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter III, §2: Proposition III.2.5(b), p. 56, and its proof, pp. 56–58 (over a perfect field $K$, for the points over an algebraic closure of $K$ of a Weierstrass curve with a cusp; the proof treats $Y^2 Z = X^3$, with the map $[X, Y, Z] \mapsto X/Y$); Remark III.2.6, p. 56, and Exercise 3.5(b), p. 105 (the points over $K$ itself).
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf), BookSurge, 2006, Chapter II, §3, "Singular cubic curves" and "Cubic curves with a cusp", pp. 56–57 (over a perfect field of characteristic other than $2$).
