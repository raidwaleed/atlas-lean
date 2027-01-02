# Angles between resolution cones at a tritomy of an unrooted tree

A dissimilarity map on the leaf set $[n]$ is read as a vector in $\mathbb R^{n(n-1)/2}$, with one coordinate for each unordered pair of distinct leaves and the Euclidean inner product. For $S \subseteq [n]$ with complement $S^c$ let $\delta_{S|S^c}$ be the vector with the entry $1$ at each pair with exactly one leaf in $S$ and $0$ at the other pairs: for a split $S|S^c$ of $[n]$ this is the split pseudometric.

Let $A$, $B$, $C$, $D$ be four nonempty pairwise disjoint sets with union $[n]$, of sizes $a$, $b$, $c$, $d$. Let $\mathcal S$ be a set of subsets of $[n]$ that contains $A$, $B$, $C$ and $D$, such that for every $S \in \mathcal S$ one of $S$ and $S^c$ is contained in one of $A$, $B$, $C$, $D$. In the intended case $\mathcal S$ gives the splits of the edges of an unrooted phylogenetic tree $T$ with a single **tritomy** (a node of degree $4$): $A$, $B$, $C$, $D$ are the leaf sets of the four parts of $T$ that are left when the tritomy is removed, they give the splits at the tritomy, and every other split is given by either of its sides.

Let $T_{XY}$ be the resolution of $T$ that adds the split $X \cup Y \,|\, \text{rest}$. The **angle between the resolution cones** of $T_{AB}$ and $T_{AC}$ is the angle between the components of $\delta_{A \cup B|C \cup D}$ and $\delta_{A \cup C|B \cup D}$ orthogonal to the span of the vectors $\delta_{S|S^c}$, $S \in \mathcal S$.

**Theorem.** The angle between the resolution cones of $T_{AB}$ and $T_{AC}$ is

$$\arccos\Big(-\frac{bc + ad}{\sqrt{(a+b)(a+c)(b+d)(c+d)}}\Big).$$

## Remarks

The source's claims beyond the statement above. The tree metrics compatible with a phylogenetic tree $T$ form a simplicial cone $C_T$ whose extreme rays are the vectors $\delta_{S|S^c}$ for the splits $S|S^c$ of $T$. If $T$ has a single tritomy, this cone is the common facet of the three cones of its binary resolutions. Near a generic point of $C_T$ the space of all tree metrics on $[n]$ looks like $\mathbb R^{\dim C_T} \times K_T$, where $K_T$ is a fan of three rays in a $2$-dimensional plane orthogonal to $C_T$. The ray of a resolution in $K_T$ is spanned by the component orthogonal to $\operatorname{span} C_T$ of the extreme ray that its cone adds to $C_T$. So the angle above is the angle between the rays of the two resolution cones in $K_T$.

The library also proves that the plane $\operatorname{span} K_T$ is $2$-dimensional. Equality of the three angles is not tied to equal sizes: for the sizes $(a, b, c, d) = (k, 1, 1, 1)$ the formula gives the cosine $-\frac{1+k}{2(k+1)} = -\frac12$ for each of the three pairs, so all three angles are $120^\circ$ for every $k \ge 1$.

The case of equidistant trees is on the page [angles between resolution cones at a tritomy of an equidistant tree](angles-between-resolution-cones-at-a-tritomy.md).

## Proof sketch

For disjoint sets of leaves $X, Y$ let $\delta_{X|Y}$ be the vector with the entry $1$ at each pair with one leaf in $X$ and the other in $Y$, and $0$ elsewhere, so $\|\delta_{X|Y}\|_2^2 = |X|\,|Y|$. Put $N = (ab+cd)(ac+bd) + (ab+cd)(ad+bc) + (ac+bd)(ad+bc)$. The component of $\delta_{A \cup B|C \cup D}$ orthogonal to the span of the $\delta_{S|S^c}$, $S \in \mathcal S$, is $2/N$ times

$$-(a+b)cd(c+d)\,\delta_{A|B} + bd(bc+ad)\,\delta_{A|C} + bc(ac+bd)\,\delta_{A|D} + ad(ac+bd)\,\delta_{B|C} + ac(bc+ad)\,\delta_{B|D} - ab(a+b)(c+d)\,\delta_{C|D}.$$

To see this, check that this vector $p_{AB}$ is orthogonal to $\delta_{S|S^c}$ for every $S$ contained in one of the four sets, and that $\delta_{A \cup B|C \cup D} - p_{AB}$ is a combination of the vectors $\delta_{S|S^c}$ for $S = A, B, C, D$. The component $p_{AC}$ is found by exchanging $B$ and $C$. The six vectors $\delta_{X|Y}$ have disjoint supports, so $\|p_{AB}\|^2 = m\,(a+b)(c+d)$, $\|p_{AC}\|^2 = m\,(a+c)(b+d)$ and $\langle p_{AB}, p_{AC}\rangle = -m\,(bc+ad)$ with $m = 4abcd/N$, which gives the angle. The same computation can be made with an orthogonal basis of $\operatorname{span} C_T$ adapted to the four sets.

## Sources

- Ruth Davidson, Seth Sullivant, "Distance-based phylogenetic methods around a polytomy", arXiv (2013). Section 2 (Proposition 2.2, local structure $\mathbb R^k \times K_T$), Section 3 (Theorem 3.8, Corollary 3.9). <https://doi.org/10.48550/arXiv.1307.5908>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 11(2) (2014), 325–335, <https://doi.org/10.1109/tcbb.2014.2309592>; locators above refer to the arXiv version.
