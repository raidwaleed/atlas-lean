# Hausdorff–Young inequality on a locally compact abelian group

Let $G$ be a locally compact Hausdorff abelian group with a [regular](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md) [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $m$ on its Borel sets, and let $\widehat G$ be its [Pontryagin dual](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md), with the compact-open topology. For $f \in L^1(G)$ put

$$\widehat f(\chi) = \int_G f(x)\,\overline{\chi(x)}\,dm(x) \qquad (\chi \in \widehat G).$$

Let $\widehat m$ be a regular Haar measure on $\widehat G$ that is normalised for the Plancherel theorem, that is,

$$\int_{\widehat G} |\widehat f|^2\,d\widehat m = \int_G |f|^2\,dm \qquad \text{for every } f \in L^1(G) \cap L^2(G).$$

Let $1 \le p \le 2$, and let $q \in [2, \infty]$ be given by $\frac1p + \frac1q = 1$, so that $q = \infty$ when $p = 1$. Then

$$\|\widehat f\|_{L^q(\widehat G)} \le \|f\|_{L^p(G)} \qquad \text{for every } f \in L^1(G) \cap L^p(G).$$

Moreover, $f \mapsto \widehat f$ extends uniquely from $L^1(G) \cap L^p(G)$ to a bounded linear map $L^p(G) \to L^q(\widehat G)$, and the norm of this map is at most $1$.

## Remarks

The Plancherel theorem for $G$ and $m$ states that there is exactly one regular Haar measure $\widehat m$ with this normalisation.

For a finite group $G$ with the counting measure $m$, the measure $\widehat m$ gives the mass $1/|G|$ to each character. See [Hausdorff–Young inequality on a finite abelian group](../../discrete-fourier-analysis/hausdorff-young-inequality-on-finite-abelian-gro/hausdorff-young-dft.md) for this case with $1 < p \le 2$.

These remarks are not part of the statement.

## Expansion

Let $f \in L^1(G)$. Then $|\widehat f(\chi)| \le \|f\|_1$ for every $\chi$. The function $\widehat f$ is continuous on $\widehat G$: for $\varepsilon > 0$ there is a compact set $K \subseteq G$ with $\int_{G \setminus K} |f|\,dm < \varepsilon$, since the sets $\{|f| > 1/n\}$ have finite measure and are therefore inner regular, and if $|\chi - \chi_0| < \varepsilon$ on $K$, then $|\widehat f(\chi) - \widehat f(\chi_0)| \le \varepsilon\,\|f\|_1 + 2\varepsilon$. The bound $|\widehat f(\chi)| \le \|f\|_1$ is the case $p = 1$, and the case $p = 2$ is the normalisation of $\widehat m$. Let $1 < p < 2$ and put $\theta = 2/q$. Then $0 < \theta < 1$ and $p\,(1 - \theta/2) = 1$.

*Simple functions.* Let $f = \sum_j a_j 1_{E_j}$ be a finite sum with $a_j \ne 0$ and pairwise disjoint Borel sets $E_j \subseteq G$ with $0 < m(E_j) < \infty$, and let $g = \sum_k b_k 1_{F_k}$ be a sum of the same kind on $\widehat G$ with $\|g\|_p = 1$. For $z \in \mathbb C$ put

$$f_z = \sum_j |a_j|^{p(1 - z/2)}\,\frac{a_j}{|a_j|}\,1_{E_j}, \qquad g_z = \sum_k |b_k|^{p(1 - z/2)}\,\frac{b_k}{|b_k|}\,1_{F_k}, \qquad \Phi(z) = \int_{\widehat G} \widehat{f_z}\,g_z\,d\widehat m.$$

Then $f_\theta = f$ and $g_\theta = g$. The function $\Phi$ is a finite linear combination of functions $z \mapsto c^{\,p(1 - z/2)}$ with $c > 0$, so it is entire, and it is bounded for $0 \le \operatorname{Re} z \le 1$.

If $\operatorname{Re} z = 0$, then $|f_z| = |f|^p$ and $|g_z| = |g|^p$, so $|\widehat{f_z}| \le \|f\|_p^p$ everywhere, $\|g_z\|_1 = 1$ and $|\Phi(z)| \le \|f\|_p^p$. If $\operatorname{Re} z = 1$, then $|f_z| = |f|^{p/2}$ and $|g_z| = |g|^{p/2}$, so $\|\widehat{f_z}\|_2 = \|f_z\|_2 = \|f\|_p^{p/2}$, $\|g_z\|_2 = 1$ and $|\Phi(z)| \le \|f\|_p^{p/2}$ by the Cauchy–Schwarz inequality. The three-lines inequality at $\theta$ gives

$$\Big|\int_{\widehat G} \widehat f\,g\,d\widehat m\Big| = |\Phi(\theta)| \le \|f\|_p^{p(1-\theta)}\,\|f\|_p^{p\theta/2} = \|f\|_p^{p(1 - \theta/2)} = \|f\|_p.$$

*From this bound to the norm.* Let $f$ be as in the first step. For $n \ge 1$ let $B_n = \{\chi : |\widehat f(\chi)| > 1/n\}$. Since $f \in L^1(G) \cap L^2(G)$, the function $\widehat f$ is square-integrable, so $\widehat m(B_n) < \infty$. The function $h = \overline{\widehat f}\,|\widehat f|^{q-2}\,1_{B_n}$ is bounded and vanishes outside $B_n$, so it is a uniform limit of simple functions that vanish outside $B_n$; sets of measure $0$ may be left out of such a function. The bound above, applied to multiples of these simple functions, gives in the limit $\big|\int \widehat f\,h\,d\widehat m\big| \le \|f\|_p\,\|h\|_p$. Put $I_n = \int_{B_n} |\widehat f|^q\,d\widehat m$, which is finite. Since $(q-1)p = q$, the last inequality says $I_n \le \|f\|_p\,I_n^{1/p}$, so $I_n^{1/q} \le \|f\|_p$. Let $n \to \infty$: by monotone convergence $\|\widehat f\|_q \le \|f\|_p$.

*All functions.* Let $f \in L^1(G) \cap L^p(G)$; after a change on a set of measure $0$ it is a Borel function. There are simple functions $f_n$ on $G$ with $|f_n| \le 2|f|$ and $f_n \to f$ at every point. By dominated convergence $f_n \to f$ in $L^1(G)$ and in $L^p(G)$. Hence $\widehat{f_n} \to \widehat f$ uniformly on $\widehat G$, and Fatou's lemma gives $\|\widehat f\|_q \le \liminf_n \|\widehat{f_n}\|_q \le \lim_n \|f_n\|_p = \|f\|_p$.

The space $L^1(G) \cap L^p(G)$ contains the simple functions in $L^p(G)$, so it is dense in $L^p(G)$, and $L^q(\widehat G)$ is complete. This gives the extension. This is a proof, and it is not part of the statement.

- Source-check: look in Folland's book for the Hausdorff–Young inequality on a locally compact abelian group, compare the statement with it and give the place.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Regular measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Hadamard three-lines inequality in a normed complex space](../../../banach-spaces/interpolation-of-banach-couples/complex-interpolation/three-lines.md)
- [Simple functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for the Cauchy–Schwarz inequality
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Unique bounded extension of a bounded linear map from a dense subspace](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md)

## Sources

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016 (not read; unverified).
