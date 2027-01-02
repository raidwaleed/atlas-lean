# Order and commutation of iterated weak partials

Let $\Omega\subseteq\mathbb R^n$ be open, let $k\ge1$ be an integer and $1\le p\le\infty$, and take a real $u\in W^{k,p}(\Omega)$. Write $D^\alpha$ for the weak derivative with multi-index $\alpha\in\mathbb N_0^n$ of order $|\alpha|=\sum_j\alpha_j$, with $D^0u=u$.

For $1\le |\alpha|\le k$, one has $D^\alpha u\in W^{k-|\alpha|,p}(\Omega)$, where $W^{0,p}(\Omega)=L^p(\Omega)$. For every $\beta\in\mathbb N_0^n$ with $|\alpha|+|\beta|\le k$, both iterated weak derivatives exist and

$$
D^\beta(D^\alpha u)=D^{\alpha+\beta}u=D^\alpha(D^\beta u)
\qquad\text{Lebesgue-almost everywhere in }\Omega.
$$

## Proof sketch

One proof uses:

- [Partial derivatives preserve test functions](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/is-test-function-on-partial-deriv.md): apply this once per coordinate differentiation. For each test $\varphi$ on $\Omega$, $D^\beta\varphi$ is a test supported in the support of $\varphi$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): adjacent derivatives commute on the smooth test. Thus $\int_\Omega D^\alpha u\,D^\beta\varphi=(-1)^{|\alpha|}\int_\Omega u D^{\alpha+\beta}\varphi=(-1)^{|\beta|}\int_\Omega D^{\alpha+\beta}u\,\varphi$. The derivative of combined order is already in $L^p(\Omega)$ and represents the iterated weak derivative. Exchanging the two indices gives the reverse order. By weak-derivative uniqueness (Lemma 1.4 and Corollary 1.6), representatives with these test integrals agree almost everywhere.

## Remarks

The source's claims beyond the statement above. In the same lemma the source also states that $W^{k,p}(\Omega)$ is closed under real linear combinations, with $D^\alpha$ linear on it; that $u\in W^{k,p}(\Omega')$ for every open $\Omega'\subset\Omega$; and Leibniz's formula $D^\alpha(\eta u)=\sum_{\beta\le\alpha}\binom{\alpha}{\beta}D^\beta\eta\,D^{\alpha-\beta}u$ for $\eta\in C_0^\infty(\Omega)$, with $\eta u\in W^{k,p}(\Omega)$ (Kinnunen, 2026, Lemma 1.14(3)–(5), p. 9).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§1.3, Lemma 1.14(1)–(2), statement and proof, pp. 9–10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12); [§1.2, Definition 1.8 and exponent conventions, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
