# Stability hierarchy for fixed points of diploid selection

**Selection map.** Consider one locus with a finite set of $n$ alleles in a randomly mating diploid population. Let $A\in\mathbb R^{n\times n}$ be a symmetric fitness matrix with positive entries, $A_{ij}$ the fitness of the genotype $ij$, and let $\Delta=\{x\in\mathbb R^n:x_i\ge0,\ \sum_ix_i=1\}$ be the simplex of the allele frequencies. The [mean fitness](../../natural-selection-fisher-s-theorem-and-the-price/diploid-mean-fitness.md) is $\pi(x)=x^{\top}Ax$, and [diploid selection](../../natural-selection-fisher-s-theorem-and-the-price/diploid-select.md) acts by the map

$$
f_i(x)=x_i\,\frac{(Ax)_i}{\pi(x)},\qquad i=1,\dots,n.
$$

A fixed point is a point $x\in\Delta$ with $f(x)=x$. Distances are taken in the maximum norm.

**Kinds of stability.** Let $x\in\Delta$, and let $T_x$ be the space of the vectors $y\in\mathbb R^n$ with $\sum_iy_i=0$ and $y_i=0$ whenever $x_i=0$.

- $x$ is Nash stable when it is a symmetric Nash equilibrium of the matrix game $A$, that is, $z^{\top}Ax\le x^{\top}Ax$ for all $z\in\Delta$, and $y^{\top}Ay\le0$ for all $y\in T_x$.
- $x$ is strict Nash stable when it is a symmetric Nash equilibrium of $A$, $(Ax)_i<x^{\top}Ax$ for every $i$ with $x_i=0$, and $y^{\top}Ay<0$ for all nonzero $y\in T_x$.
- A fixed point $x$ is stable when for every $\varepsilon>0$ there is a $\delta>0$ such that $\|f^m(z)-x\|<\varepsilon$ for all $m\ge0$ and all $z\in\Delta$ with $\|z-x\|<\delta$.
- A fixed point $x$ is asymptotically stable when it is stable and there is a $\delta>0$ such that $f^m(z)\to x$ as $m\to\infty$ for all $z\in\Delta$ with $\|z-x\|<\delta$.
- A fixed point $x$ is linearly stable when every complex eigenvalue of the matrix of the partial derivatives $\partial f_i/\partial x_j$ at $x$, taken for the formula above on $\mathbb R^n$, has modulus at most $1$. Otherwise it is linearly unstable.

**Theorem.** Under these assumptions on $A$:

1. every strict Nash stable point is an asymptotically stable fixed point, every stable fixed point is Nash stable, and a point is Nash stable if and only if it is a linearly stable fixed point;
2. a fixed point is stable if and only if it is a local maximum of $\pi$ on $\Delta$;
3. a fixed point is asymptotically stable if and only if it is a strict local maximum of $\pi$ on $\Delta$;
4. the set of the $z\in\Delta$ for which $f^m(z)$ converges to a linearly unstable fixed point has Lebesgue measure zero: for every $i_0$, deleting the coordinate $i_0$ maps this set onto a Lebesgue null set in $\mathbb R^{n-1}$.

See [Losert–Akin convergence theorem for diploid selection](losert-akin-convergence-for-diploid-selection.md).

## Remarks

Asymptotically stable points are stable by definition, so the first part gives, for sets of points,

$$
\text{strict Nash stable}\subseteq\text{asymptotically stable}\subseteq\text{stable}\subseteq\text{Nash stable}=\text{linearly stable}.
$$

A point $x\in\Delta$ is a fixed point of $f$ if and only if $(Ax)_i=\pi(x)$ for every $i$ with $x_i>0$.

The map $f$ is a discrete replicator dynamics for the symmetric coordination game $(A,A)$, in which both players have the payoff matrix $A$. At the mixed strategies $x$ and $y$ both players receive $x^{\top}Ay$. This common payoff is a potential of the game, and when both play $x$ it is the mean fitness $\pi(x)=x^{\top}Ax$.

By the Losert–Akin theorem every orbit of $f$ in $\Delta$ converges to a fixed point. With the last part of the theorem, for all initial frequencies outside a set of Lebesgue measure zero the limit is a linearly stable fixed point. So genetic diversity [survives](np-hardness-of-predicting-survival-of-genetic-diversity.md) exactly when the initial frequencies whose orbits converge to a linearly stable fixed point with at least two alleles of positive frequency form a set of positive Lebesgue measure in the sense of the last part of the theorem: deleting one coordinate maps this set onto a set of positive Lebesgue measure in $\mathbb R^{n-1}$.

These remarks are not part of the formal statement.

## Proof sketch

The mean fitness $\pi$ strictly increases at every step that changes the allele frequencies. This is the Baum–Eagon / Lyubich fundamental theorem for this dynamics, see [Diploid selection strictly increases mean fitness off equilibria](../diploid-mean-fitness-lt-diploid-mean-fit.md), and it leads to the description of the stable fixed points as local maxima of $\pi$. Nash stability joins the first-order condition for a local maximum of $\pi$ on the simplex with negative semidefiniteness of $A$ on the tangent space of the face spanned by the support; for positive $A$ it coincides with linear stability. The statement on Lebesgue measure uses the center-stable manifold theorem: near a linearly unstable fixed point the points that never leave a neighbourhood lie on a lower-dimensional manifold, and since $f$, as a map of the simplex to itself, is a local diffeomorphism on the interior, countably many preimages of null sets remain null.

## Sources

- Ruta Mehta, Ioannis Panageas, Georgios Piliouras, Sadra Yazdanbod, "The Complexity of Genetic Diversity", in *24th Annual European Symposium on Algorithms (ESA 2016)*, LIPIcs 57 (2016), 65:1–65:17, <https://doi.org/10.4230/LIPIcs.ESA.2016.65>; preprint arXiv:1411.6322, <https://doi.org/10.48550/arXiv.1411.6322>. Numbering of arXiv v2: Section 4 (Theorem 4.7, Definition 4.9, Theorem 4.10), Section 5 (Definition 5.1, Lemmas 5.3–5.5, Theorem 5.6).
