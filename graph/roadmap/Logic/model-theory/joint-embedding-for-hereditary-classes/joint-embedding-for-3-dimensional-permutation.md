# Joint embedding for 3-dimensional permutation classes is undecidable

No algorithm decides, given finitely many forbidden 3-dimensional permutations, whether the class of 3-dimensional permutations avoiding them has the joint embedding property; the same holds in every dimension $n \geq 3$. For ordinary permutations ($n = 2$) the question, Ruškuc's atomicity problem, is left open by the source.

**Definition.** An *$n$-dimensional permutation* is a finite structure $(A, <_1, \dots, <_n)$ with $n$ linear orders on the same set $A$; ordinary permutations are the case $n = 2$, and embeddings are injective maps preserving all $n$ orders. An *$n$-dimensional permutation class* is a class of finite $n$-dimensional permutations closed under isomorphism and substructures; it is *finitely constrained* if it consists of all structures that embed none of finitely many given forbidden $n$-dimensional permutations.

**Theorem (Braunfeld).** There is no algorithm that, given a finite set of forbidden 3-dimensional permutations, decides whether the corresponding 3-dimensional permutation class has the [joint embedding property](joint-embedding-property.md).

**Corollary.** For every $n \geq 3$, the joint embedding property is undecidable for $n$-dimensional permutation classes given by finitely many forbidden $n$-dimensional permutations.

For hereditary classes of permutations, the joint embedding property is the same as atomicity, not being a union of two proper subclasses.

## Depends on

- [Joint embedding property](joint-embedding-property.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Expansion

The proof reduces from string tiling problems, a variant of the tiling problem with two tile types and rules on strings of neighbouring tiles, into which ordinary tiling problems encode. From a string tiling problem $\mathcal T$ one builds a finitely constrained 3-dimensional permutation class $\mathcal Q_{\mathcal T}$ and two countable structures $A^*$ and $B^*$, made of grids and tiles, whose finite substructures all belong to the class. Any joint embedding of $A^*$ and $B^*$ encodes a solution, and a solution yields the joint embedding property for the whole class.

- Define a string tiling problem $\mathcal T = (k, C, H, V)$ as a length $k \ge 1$, a set $C \subseteq \{0, 1\}^k$ of strings over the two tile types $0$ and $1$, and two relations $H, V \subseteq C \times C$. A solution of it is a map $\tau : \mathbb N^2 \to \{0, 1\}$ for which the strings $\sigma_{x, y} = \tau(x, y)\, \tau(x + 1, y) \cdots \tau(x + k - 1, y)$ satisfy $(\sigma_{x, y}, \sigma_{x + k, y}) \in H$ and $(\sigma_{x, y}, \sigma_{x, y + 1}) \in V$ for all $x, y \in \mathbb N$ (Cherlin, 2011, Definition 7.5, for maps on $\mathbb Z^2$).
- Prove that it is undecidable whether a string tiling problem has a solution. Each tile type of an ordinary tiling problem is written as a string whose two ends can be recognised in a row (Cherlin, 2011, Lemma 7.6, for $\mathbb Z^2$; used without proof in Braunfeld, 2021, Section 2.1). Both kinds of problem have a solution on $\mathbb N^2$ exactly when they have one on $\mathbb Z^2$, by restriction and by compactness.
- Rules that compare single tiles are not enough. Suppose that each rule only forbids a given tile type at a given horizontal distance $d \le D$ to the right of, or directly above, another given tile type, as the tiling rules are worded in Braunfeld, 2021, Section 2.1. Prove that such a problem with two tile types has a solution exactly when it has one whose rows repeat with period one or two, and that this is decidable: a finite graph whose vertices remember the last $D$ columns of two consecutive rows has to contain a cycle.
- Prove that a class of finite structures in a finite relational language that is closed under isomorphism and substructures has the joint embedding property if and only if any two countable structures whose finite substructures all lie in the class embed in a common countable structure with the same property, by compactness (used without proof in Braunfeld, 2021, Section 2.2). The source therefore works with countable canonical models.
- Prove that from every string tiling problem $\mathcal T$ one can compute a finite set $\mathcal F_{\mathcal T}$ of 3-dimensional permutations such that, if $\mathcal T$ has a solution, any two members of the class $\mathcal Q_{\mathcal T}$ of 3-dimensional permutations with no substructure in $\mathcal F_{\mathcal T}$ have a joint embedding in $\mathcal Q_{\mathcal T}$ whose two images are disjoint (Braunfeld, 2021, Sections 4 and 6.2, proof of Lemma 6.4). The forbidden permutations have to test the rules of $\mathcal T$ on whole strings: Constraint 12 of the source forbids pairs of tiles, and in its place one forbids every tiled configuration of $2k$ consecutive grid points of a row whose strings $(\sigma, \sigma')$ are not in $H$, and every tiled configuration of $k$ consecutive grid points of a row and the $k$ points directly above them whose strings $(\sigma, \sigma')$ are not in $V$.
- Define the canonical models $A^*$ and $B^*$, countable structures whose finite substructures all lie in $\mathcal Q_{\mathcal T}$. Each is built on two infinite paths: it has a grid point for every pair of points of the first path and a set of two tiles, one of each type, for every pair of points of the second, and the grid of either structure can only be tiled by tiles of the other (Braunfeld, 2021, Section 3.2 and proof of Lemma 6.5).
- Prove that every joint embedding of $A^*$ and $B^*$ in a structure whose finite substructures lie in $\mathcal Q_{\mathcal T}$ tiles the grid of $A^*$ or the grid of $B^*$ and gives a solution of $\mathcal T$, and conclude that if $\mathcal Q_{\mathcal T}$ has the joint embedding property, then $\mathcal T$ has a solution (Braunfeld, 2021, Lemma 6.5).
- Prove that for $n \ge 3$ and a finitely constrained 3-dimensional permutation class $\mathcal C$, the class $L(\mathcal C)$ of $n$-dimensional permutations whose reduct to the first three orders lies in $\mathcal C$ is finitely constrained (stated without proof in Braunfeld, 2021, proof of Corollary 6.7).
- Prove that if $L(\mathcal C)$ has the joint embedding property, then so does $\mathcal C$ (Braunfeld, 2021, proof of Corollary 6.7).
- Prove that if any two members of $\mathcal C$ have a joint embedding in $\mathcal C$ with disjoint images, then $L(\mathcal C)$ has the joint embedding property (not covered in Braunfeld, 2021, proof of Corollary 6.7).

## Sources

- S. Braunfeld, "The undecidability of joint embedding for 3-dimensional permutation classes", *Discrete Mathematics & Theoretical Computer Science* 22(2), Permutation Patterns 2019, 2021, paper 6165, doi:10.46298/dmtcs.6165; read as arXiv:2002.11494v4, <https://arxiv.org/abs/2002.11494v4>: Theorem 1.3 (statement), Theorem 6.6 and Corollary 6.7 of arXiv:2002.11494v4 with their proofs, and Section 2 (string tiling problems).
- G. Cherlin, "Forbidden substructures and combinatorial dichotomies: WQO and universality", *Discrete Mathematics* 311(15):1543–1584, 2011, doi:10.1016/j.disc.2011.03.014; read in the author's open-access copy at <https://sites.math.rutgers.edu/~cherlin/Paper/2011Dichotomies.pdf>: Definition 7.5 (string tile sets) and Lemma 7.6 with its proof.
