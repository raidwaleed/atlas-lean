# VC dimension of the positive sets of a vector space of functions

Let $X$ be a set and $F$ a vector subspace of the real functions $\mathbb{R}^X$, and let $\mathcal{P}_F = \{x \mapsto [f(x) > 0] : f \in F\}$ be the class of sets on which some $f \in F$ is positive. A class shatters a finite set $S \subseteq X$ if for every $T \subseteq S$ some set of the class meets $S$ exactly in $T$. Its VC dimension is the largest size of a finite set that it shatters, and $\infty$ if these sizes are unbounded; for finite $X$ compare [The VC dimension is at most the size of the ground set](../../../../../../Combinatorics/extremal-set-theory/vc-dim-le-card.md).

**Theorem.** $\mathrm{VCdim}(\mathcal{P}_F) = \dim F$, where both sides are $\infty$ if $F$ is infinite-dimensional. More precisely, for every $n \in \mathbb{N}$, the class $\mathcal{P}_F$ shatters some set of $n$ points of $X$ if and only if $n \le \dim F$.

## Proof sketch

If $n$ points $x_1, \dots, x_n$ are shattered, the $n \times 2^n$ matrix $B$ of values $f_j(x_i)$ of functions realizing all sign patterns has rank $n$. Suppose that $\nu \ne 0$ and $\nu^\top B = 0$; replacing $\nu$ by $-\nu$ if necessary, let some entry of $\nu$ be positive. The column of a function that is positive exactly at the points $x_i$ with $\nu_i > 0$ has positive inner product with $\nu$, a contradiction. So $n$ linearly independent functions of $F$ exist and $\dim F \ge n$. Conversely, if $f_1, \dots, f_n \in F$ and points $x_1, \dots, x_n$ make the matrix $(f_j(x_i))$ invertible, every sign pattern $\varepsilon$ is realized by solving $A v = \varepsilon$ with this matrix $A$, so the points are shattered. Such functions and points exist for every $n \le \dim F$, by induction on $n$: if $x_1, \dots, x_n$ are points at which $F$ takes all values in $\mathbb{R}^n$ and $n < \dim F$, then some nonzero $g \in F$ vanishes at all of them. Take a point $x_{n+1}$ where $g(x_{n+1}) \ne 0$; then adding a multiple of $g$ changes the value at $x_{n+1}$ arbitrarily and keeps the values at $x_1, \dots, x_n$.

## Remarks

The source's claims beyond the statement above.

In particular, the theorem above gives the VC dimension of halfspaces:

1. homogeneous halfspaces $x \mapsto [\langle w, x\rangle > 0]$, $w \in \mathbb{R}^d$, on $\mathbb{R}^d$ have VC dimension $d$ (the standard basis is shattered); see [VC dimension of homogeneous halfspaces](vc-dimension-of-homogeneous-halfspaces.md);
2. affine halfspaces $x \mapsto [\langle w, x\rangle + b > 0]$, $(w, b) \in \mathbb{R}^{d+1}$, have VC dimension $d+1$ (the origin and the standard basis are shattered); see [VC dimension of affine halfspaces](../vc-dimension-of-affine-halfspaces/halfspace-class-vc-dim.md).

The following parametrized form is derived here and is not stated in this form in the cited sources. For a linear map $\Phi : V \to \mathbb{R}^X$ from a finite-dimensional real vector space, the class $\{x \mapsto [\Phi(v)(x) > 0] : v \in V\}$ is $\mathcal{P}_F$ for $F = \Phi(V)$, so no set of more than $\dim \Phi(V) \le \dim V$ points is shattered; if some $n = \dim V$ points $x_1, \dots, x_n$ make $v \mapsto (\Phi(v)(x_j))_j$ surjective onto $\mathbb{R}^n$, then $\dim \Phi(V) = \dim V$ and the VC dimension is $\dim V$. Items 1 and 2 are the cases $F = \{x \mapsto \langle w, x\rangle\}$ and $F = \{x \mapsto \langle w, x\rangle + b\}$, of dimensions $d$ and $d + 1$.

## Sources

- E. D. Sontag, "VC Dimension of Neural Networks", in C. M. Bishop (ed.), Neural Networks and Machine Learning, Springer, 1998, pp. 69-95, Section 2, equation (6), and Section 3, Theorem 1.
- S. Shalev-Shwartz and S. Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge University Press, 2014, Section 9.1.3, Theorems 9.2 and 9.3.
