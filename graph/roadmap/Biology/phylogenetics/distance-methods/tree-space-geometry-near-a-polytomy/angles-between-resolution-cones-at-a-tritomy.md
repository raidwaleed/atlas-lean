# Angles between resolution cones at a tritomy of an equidistant tree

A dissimilarity map on the leaf set $[n]$ is read as a vector in $\mathbb R^{n(n-1)/2}$, with one coordinate for each unordered pair of distinct leaves and the Euclidean inner product. For a partition $\pi$ of $[n]$ let $\delta_\pi$ be the vector with the entry $1$ at each pair of leaves in different classes of $\pi$ and $0$ at the other pairs.

Let $K$ be a set of partitions of $[n]$, let $\sigma, \tau \in K$, and let $A$, $B$, $C$ be three distinct classes of $\sigma$, of sizes $a$, $b$, $c$. Suppose that $\tau$ is $\sigma$ with $A$, $B$ and $C$ merged into one class, and that every $\pi \in K$ refines $\sigma$ or is refined by $\tau$. In the intended case $K$ is the chain of partitions of a ranked rooted tree $T$ with a single **tritomy** (a node with three children), $A$, $B$, $C$ are the daughter clades of the tritomy, and $\sigma$ and $\tau$ are the partitions just below and just above it.

For two of the classes $X, Y$ let $\rho_{XY}$ be $\sigma$ with $X$ and $Y$ merged, which belongs to the resolution $T_{XY}$ of $T$ in which $X \cup Y$ is a clade. The **angle between the resolution cones** of $T_{AC}$ and $T_{BC}$ is the angle between the components of $\delta_{\rho_{AC}}$ and $\delta_{\rho_{BC}}$ orthogonal to the span of the vectors $\delta_\pi$, $\pi \in K$.

**Theorem.** The angle between the resolution cones of $T_{AC}$ and $T_{BC}$ is

$$\arccos\Big(\frac{-c}{\sqrt{(a+c)(b+c)}}\Big).$$

## Remarks

The source's claims beyond the statement above. The equidistant (ultrametric) tree metrics compatible with a ranked rooted tree form a simplicial cone whose extreme rays are the vectors $\delta_\pi$ for the partitions $\pi$ of its chain with at least two classes. For a tree $T$ with a single tritomy this cone $C_T$ is the common facet of the three cones of its binary resolutions. Near a generic point of $C_T$ the space of all equidistant tree metrics on $[n]$ looks like $\mathbb R^{\dim C_T} \times K_T$, where $K_T$ is a fan of three rays in a $2$-dimensional plane orthogonal to $C_T$. The ray of a resolution in $K_T$ is spanned by the component orthogonal to $\operatorname{span} C_T$ of the extreme ray that its cone adds to $C_T$. So the angle above is the angle between the rays of the two resolution cones in $K_T$.

The library also proves that the plane $\operatorname{span} K_T$ is $2$-dimensional, and that the three angles are equal only when $a = b = c$, when each is $120^\circ$. Otherwise they are not all equal. Then the three sectors of the plane $\operatorname{span} K_T$ that the least-squares method maps to the three resolutions do not all have the same angle, and the same holds for UPGMA ([Voronoi and UPGMA regions around a tritomy](voronoi-and-upgma-regions-around-a-tritomy.md)).

For pairwise disjoint subsets $A_1, \dots, A_k$ of $[n]$ write $\delta_{A_1|\cdots|A_k} = \sum_{i<j} \delta_{A_i|A_j}$, where $\delta_{X|Y}$ has the entry $1$ at each pair with one leaf in $X$ and the other in $Y$, and $0$ elsewhere. For a partition $\pi$ with the classes $A_1, \dots, A_k$ this is $\delta_\pi$.

The case of unrooted trees is on the page [angles between resolution cones at a tritomy of an unrooted tree](angles-between-resolution-cones-at-a-tritomy-of-an-unrooted-tree.md).

## Proof sketch

For disjoint sets of leaves $X, Y$ let $\delta_{X|Y}$ be the vector with the entry $1$ at each pair with one leaf in $X$ and the other in $Y$, and $0$ elsewhere, so $\|\delta_{X|Y}\|_2^2 = |X|\,|Y|$. Then $\delta_{\rho_{AB}} = \delta_\sigma - \delta_{A|B}$ and $\delta_\sigma - \delta_\tau = \delta_{A|B} + \delta_{A|C} + \delta_{B|C}$. So modulo the span of the $\delta_\pi$, $\delta_{\rho_{AB}}$ agrees with

$$p_{AB} = -\frac{ac + bc}{ab + ac + bc}\,\delta_{A|B} + \frac{ab}{ab+ac+bc}\,(\delta_{A|C} + \delta_{B|C}).$$

This vector is orthogonal to every $\delta_\pi$ with $\pi \in K$: if $\pi$ refines $\sigma$, then $\delta_\pi$ is $1$ at all pairs between two of $A$, $B$, $C$, and the sum of the entries of $p_{AB}$ is $0$; if $\tau$ refines $\pi$, then $\delta_\pi$ is $0$ at these pairs. So $p_{AB}$ is the component of $\delta_{\rho_{AB}}$ in question. It is the rejection of $\delta_{A|C} + \delta_{B|C}$ from $\delta_{A|B} + \delta_{A|C} + \delta_{B|C}$. Define $p_{AC}$ and $p_{BC}$ in the same way. Then $p_{AB} + p_{AC} + p_{BC} = 0$, so the three components lie in a plane.

The vectors $\delta_{A|B}$, $\delta_{A|C}$, $\delta_{B|C}$ have disjoint supports. So $\|p_{AC}\|^2 = m\,(a + c)$, $\|p_{BC}\|^2 = m\,(b + c)$ and $\langle p_{AC}, p_{BC}\rangle = -mc$ with $m = abc/(ab + ac + bc)$, which gives the angle.

## Sources

- Ruth Davidson, Seth Sullivant, "Distance-based phylogenetic methods around a polytomy", arXiv (2013). Section 2 (Proposition 2.4, local structure $\mathbb R^k \times K_T$), Section 3 (Lemma 3.3, Corollary 3.4, Theorem 3.5). <https://doi.org/10.48550/arXiv.1307.5908>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 11(2) (2014), 325–335, <https://doi.org/10.1109/tcbb.2014.2309592>; locators above refer to the arXiv version.
