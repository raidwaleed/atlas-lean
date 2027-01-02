# Extremal values and moments of the quadratic Colless index

**Definition.** For a rooted bifurcating phylogenetic tree $T$ with $n$ leaves, the balance value of an internal node $v$ with children $v_1, v_2$ is $\mathrm{bal}_T(v) = |\kappa_T(v_1) - \kappa_T(v_2)|$, where $\kappa_T(w)$ is the number of leaves below $w$. The Colless index is $C(T) = \sum_v \mathrm{bal}_T(v)$; the *quadratic Colless index* (Q-Colless index) is

$$QC(T) = \sum_{v \in V_{\rm int}(T)} \mathrm{bal}_T(v)^2 = \sum_{v \in V_{\rm int}(T)} \big(\kappa_T(v_1) - \kappa_T(v_2)\big)^2 .$$

The value $QC(T)$ depends only on the *shape* of $T$, the isomorphism class of $T$ as a rooted tree without leaf labels. For example $QC(K_7) = 55$ for the 7-leaf caterpillar (comb) and $QC(B_7) = 2$ for the maximally balanced 7-leaf tree.

**Theorem (minimum).** For $n \ge 1$, $QC$ has a unique minimizer up to isomorphism among rooted bifurcating trees with $n$ leaves, the maximally balanced tree $B_n$: the phylogenetic trees with $n$ leaves that minimize $QC$ are precisely those of shape $B_n$, whatever the labels of the leaves. In $B_n$, each internal node with $k$ leaves below it splits them into $\lceil k/2\rceil$ and $\lfloor k/2\rfloor$. All balance values are $0$ or $1$, so $QC(B_n) = C(B_n)$.

**Theorem (maximum).** For $n \ge 1$, $QC$ has a unique maximizer up to isomorphism among rooted bifurcating trees with $n$ leaves, the caterpillar $K_n$, again whatever the labels of the leaves, with

$$QC(K_n) = \binom n3 + \binom{n-1}3 .$$

Up to tree shape, $QC$ thus has only one minimizer and only one maximizer. The maximally balanced shape also minimizes the ordinary Colless index $C$, but for a set of leaf counts $n$ of natural density one [another shape](../../tree-shape-and-balance/tree-balance-metaconcepts/bvm-affine-equivalent-to-colless.md) minimizes $C$ as well.

**Theorem (uniform model).** Under the uniform distribution on bifurcating trees with $n$ labeled leaves,

$$\mathbb E_U(QC_n) = \binom{n+1}{2}\frac{(2n-2)!!}{(2n-3)!!} - n(2n-1),$$

and for $n \ge 1$ the variance is

$$\sigma_U^2(QC_n) = \frac{2}{15}(2n-1)(7n^2+9n-1)\binom{n+1}{2} - \frac{1}{8}(5n^2+n+2)\binom{n+1}{2}\frac{(2n-2)!!}{(2n-3)!!} - \binom{n+1}{2}^2\left(\frac{(2n-2)!!}{(2n-3)!!}\right)^2.$$

**Theorem (Yule model).** With $H_n = \sum_{i\le n} 1/i$ and $H^{(2)}_n = \sum_{i\le n}1/i^2$,

$$\mathbb E_Y(QC_n) = n(n+1) - 2nH_n, \qquad \sigma^2_Y(QC_n) = \frac13\,n\big(n^3 - 8n^2 + 50n - 1 - 30H_n - 12nH^{(2)}_n\big).$$

## Expansion

Establish the root recursion for $QC$, the extremal trees, and the moments under the uniform and Yule models (the source's Lemma 1 and Theorems 3–6, Section 3).

## Sources

- Tomás M. Coronado, Arnau Mir and Francesc Rosselló, "Squaring within the Colless index yields a better balance index", arXiv:2007.14731 (2020), abstract (how often the ordinary Colless index has another minimizer) and Section 3: Theorem 3 (minimum), Theorem 4 (maximum), Theorem 5 (uniform model moments), Theorem 6 (Yule model moments), <https://doi.org/10.48550/arXiv.2007.14731>.
- The two extremal theorems are also the case $f(b) = b^2$ of results on other pages, which cite a refereed source: [The maximally balanced tree minimizes convex balance value metaconcepts](../../tree-shape-and-balance/tree-balance-metaconcepts/bvm-maximally-balanced-minimizes-convex.md), whose condition for uniqueness holds because $1 - 0 < 4 - 1$; [The caterpillar maximizes the balance value metaconcept](../../tree-shape-and-balance/tree-balance-metaconcepts/bvm-caterpillar-maximizes.md); and [Maximum value of the balance value metaconcept](../../tree-shape-and-balance/tree-balance-metaconcepts/bvm-maximum-value.md), which gives $\sum_{i=0}^{n-2} i^2 = \binom n3 + \binom{n-1}3$.
