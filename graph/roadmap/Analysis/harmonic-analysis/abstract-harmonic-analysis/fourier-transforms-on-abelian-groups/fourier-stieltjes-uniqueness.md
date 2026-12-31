# Fourier–Stieltjes transforms determine regular complex Borel measures on a locally compact abelian group

Let $G$ be a locally compact Hausdorff abelian group, and let $\widehat G$ be its [Pontryagin dual](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md), the group of continuous homomorphisms from $G$ to the complex numbers of modulus one. A complex measure $\mu$ on the Borel sets of $G$ is called regular when its total variation $|\mu|$ satisfies

$$|\mu|(E) = \sup\{|\mu|(K) : K \subseteq E,\ K \text{ compact}\}$$

for every Borel set $E \subseteq G$. Its Fourier–Stieltjes transform is the function

$$\widehat\mu(\chi) = \int_G \overline{\chi(x)}\,d\mu(x) \qquad (\chi \in \widehat G).$$

If $\mu$ and $\nu$ are regular complex Borel measures on $G$ with $\widehat\mu(\chi) = \widehat\nu(\chi)$ for every $\chi \in \widehat G$, then $\mu = \nu$.

## Expansion

Put $\lambda = \mu - \nu$. It is a regular complex measure, since $|\lambda| \le |\mu| + |\nu|$, and $\widehat\lambda = 0$.

Let $P$ be the product of one copy of the unit circle for each $\chi \in \widehat G$, and let $\beta : G \to P$ be the map $\beta(x) = (\chi(x))_{\chi}$. The space $P$ is Hausdorff, and it is compact by Tychonoff's theorem. The map $\beta$ is continuous. By Pontryagin duality the characters of $G$ separate its points, so $\beta$ is injective.

Let $m$ be the image of $\lambda$ under $\beta$, so that $m(B) = \lambda(\beta^{-1}(B))$ for every Borel set $B \subseteq P$. Then $|m|(B) \le |\lambda|(\beta^{-1}(B))$. The measure $m$ is regular: given a Borel set $B \subseteq P$ and $\varepsilon > 0$, there is a compact set $K \subseteq \beta^{-1}(B)$ with $|\lambda|(\beta^{-1}(B) \setminus K) < \varepsilon$, and $\beta(K)$ is a compact subset of $B$ with $|m|(B \setminus \beta(K)) \le |\lambda|(\beta^{-1}(B) \setminus K) < \varepsilon$.

A finite product of coordinate functions of $P$ and of their complex conjugates (the empty product is the constant $1$) becomes a character of $G$ when it is composed with $\beta$, so its integral with respect to $m$ is $0$. The linear combinations of these products form an algebra of continuous functions on $P$ that contains the constants, is closed under complex conjugation and separates the points of $P$. By the Stone–Weierstrass theorem it is dense in the space of continuous complex functions on $P$ for uniform convergence, so $\int_P g\,dm = 0$ for every continuous $g$ on $P$. Taking real functions $g$, the integrals of $g$ with respect to the real and the imaginary part of $m$ are $0$ too. These two signed measures are inner regular, so by the uniqueness in the Riesz–Markov–Kakutani theorem both are $0$. Hence $m = 0$.

Let $K \subseteq G$ be compact. Then $\beta(K)$ is compact and $\beta^{-1}(\beta(K)) = K$, because $\beta$ is injective, so $\lambda(K) = m(\beta(K)) = 0$. For a Borel set $E \subseteq G$ and $\varepsilon > 0$ there is a compact set $K \subseteq E$ with $|\lambda|(E \setminus K) < \varepsilon$, so $|\lambda(E)| \le |\lambda(K)| + \varepsilon = \varepsilon$. Hence $\lambda = 0$. This is a proof, and it is not part of the statement.

- Source-check: look in Rudin's book for the uniqueness theorem for Fourier–Stieltjes transforms, compare the statement with it and give the place.

## Depends on

- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)

## Proof depends on

- [Pontryagin duality and the self-duality of local fields](../../pontryagin-duality-and-self-duality-of-local-fields.md), for the characters separating the points of $G$
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Riesz–Markov–Kakutani representation of the dual of $C_0(X)$](../../../../MeasureTheory/integration/compact-riesz-representations/dual-of-c0-of-a-locally-compact-space.md), for the uniqueness of the measure

## Sources

- W. Rudin, *Fourier Analysis on Groups*, Interscience, 1962 (not read; unverified).
