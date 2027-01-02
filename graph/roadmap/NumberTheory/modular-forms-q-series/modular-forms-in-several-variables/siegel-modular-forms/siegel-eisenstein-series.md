# Siegel Eisenstein series for the full Siegel modular group

Let $g \ge 1$, and let $\mathfrak{H}_g$ be the Siegel upper half-space, the set of symmetric complex $g \times g$ matrices $Z$ with positive definite imaginary part. Let $\mathcal{P}$ be the set of the pairs $(C, D)$ of integral $g \times g$ matrices for which there are integral matrices $A$ and $B$ with $\begin{pmatrix} A & B \\ C & D \end{pmatrix} \in \operatorname{Sp}_{2g}(\mathbb{Z})$. The group $\operatorname{GL}_g(\mathbb{Z})$ acts on $\mathcal{P}$ by $U \cdot (C, D) = (UC, UD)$. For an even integer $k$ and $Z \in \mathfrak{H}_g$ consider the series

$$
E_k(Z) = \sum_{(C, D) \in \operatorname{GL}_g(\mathbb{Z}) \backslash \mathcal{P}} \det(CZ + D)^{-k} ,
$$

whose terms do not depend on the choice of the pair in its orbit because $k$ is even. If $k > g + 1$, then:

1. The series converges absolutely, and uniformly on compact subsets of $\mathfrak{H}_g$, and $E_k$ is holomorphic.
2. $E_k\bigl( (AZ + B)(CZ + D)^{-1} \bigr) = \det(CZ + D)^k E_k(Z)$ for all $\begin{pmatrix} A & B \\ C & D \end{pmatrix} \in \operatorname{Sp}_{2g}(\mathbb{Z})$.
3. For every $\varepsilon > 0$ the function $E_k$ is bounded on the set of the $Z$ for which $\operatorname{Im} Z - \varepsilon 1_g$ is positive semidefinite.
4. $E_k(i \lambda 1_g) \to 1$ as $\lambda \to \infty$; so $E_k$ is not zero.

## Expansion

The absolute value of a term, multiplied by $(\det \operatorname{Im} Z)^{k/2}$, is $(\det \operatorname{Im} \gamma Z)^{k/2}$ for a matrix $\gamma$ with lower blocks $C$ and $D$. On a compact set these values change at most by a bounded factor, so each term is bounded by a constant times the integral of $(\det \operatorname{Im})^{k/2}$, for the invariant measure, over the image under $\gamma$ of a small neighbourhood of $Z$. The images overlap a bounded number of times modulo the matrices with $C = 0$, and $\det \operatorname{Im}$ is bounded on their union. So the series is dominated by an integral over symmetric matrices $X$ modulo $1$ and Minkowski-reduced matrices $Y$ with bounded determinant, which is finite for $k > g + 1$. For the third claim, $|\det(C(X + iY) + D)|$ does not decrease when a positive semidefinite matrix is added to $Y$, so the bound at $Y = \varepsilon 1_g$, which is uniform in $X$, is enough. In the last limit the terms with $C \ne 0$ tend to $0$, and the pairs with $C = 0$ form one orbit, whose term is $1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Klingen's book for the Eisenstein series of the full modular group and in Braun's article for their convergence, compare the statement and the condition $k > g + 1$ with them and give the places.

## Depends on

- [The Siegel upper half space](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The integral symplectic group](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/sp.md)

## Proof depends on

- [The action of the symplectic group on the Siegel upper half space](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/smul-properties-of-mem-sp.md)
- [The determinant of `Im(γ · τ)`](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/det-map-im-smul.md)
- [A highest point of a Siegel orbit](../../../../AlgebraicGeometry/abelian-varieties/theta-height/highest-point-of-a-siegel-orbit.md)
- [Minkowski reduction with adjacent signs](../../../../AlgebraicGeometry/abelian-varieties/theta-height/minkowski-reduction-with-adjacent-signs.md)
- [Minkowski's fundamental inequality for reduced forms](../../../diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/prod-diag-le-pow-mul-det.md)
- [Weierstrass convergence theorem in several variables](../../../../Analysis/complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md)

## Sources

- H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge Studies in Advanced Mathematics 20, Cambridge University Press, 1990 (not read; unverified).
- H. Braun, "Konvergenz verallgemeinerter Eisensteinscher Reihen", *Mathematische Zeitschrift* 44 (1939), 387–397 (not read; unverified).
