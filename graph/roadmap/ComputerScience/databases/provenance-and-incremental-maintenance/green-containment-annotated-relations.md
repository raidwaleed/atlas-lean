# Green: containment of conjunctive queries on annotated relations

Containment of conjunctive queries over relations annotated by provenance semirings is decidable for N[X], B[X], Trio(X), Why(X) and PosBool(X); for PosBool(X) it is ordinary containment, for Why(X) it is a covering homomorphism, and N[X]-equivalence is isomorphism.

**Theorem (Green, 2011).** Conjunctive queries are $q(\bar u) \leftarrow \alpha_1, \dots, \alpha_m$ over relation symbols, without constants; the body is a multiset, so an atom that occurs twice multiplies the annotation of its image twice. The set $X$ of annotation variables is infinite, so that every atom occurrence of a query can be given a variable of its own. For a commutative semiring $K$ with its natural preorder $a \le_K b$ iff $b = a + c$ for some $c \in K$ (a partial order for each semiring below), a query $Q_1$ is *$K$-contained* in $Q_2$ if $Q_1(I)(t) \le_K Q_2(I)(t)$ for every $K$-instance $I$ and every tuple $t$; $Q_1$ and $Q_2$ are *$K$-equivalent* if they are $K$-contained in each other. A homomorphism $h : Q_2 \to Q_1$ maps variables of $Q_2$ to variables of $Q_1$, the head of $Q_2$ to the head of $Q_1$, and atoms of $Q_2$ to atoms of $Q_1$; it is *surjective on atoms* if the occurrences of atoms in $Q_2$ can be mapped onto the occurrences in $Q_1$, each to an occurrence of its image. Then:

1. for each of the semirings $\mathbb N[X]$, $\mathbb B[X]$, $\mathrm{Trio}(X)$, $\mathrm{Why}(X)$ and $\mathrm{PosBool}(X)$, $K$-containment of conjunctive queries and of unions of conjunctive queries is decidable;
2. for $K = \mathrm{PosBool}(X)$, $Q_1$ is $K$-contained in $Q_2$ iff $Q_1$ is contained in $Q_2$ under set semantics, i.e. iff there is a homomorphism $Q_2 \to Q_1$ (Chandra–Merlin);
3. for $K = \mathrm{Why}(X)$, a conjunctive query $Q_1$ is $K$-contained in a conjunctive query $Q_2$ iff there is a homomorphism $h : Q_2 \to Q_1$ that is surjective on atoms (for example, $R(x), R(x)$ is not contained in $R(x)$, since $\{\{a\}, \{b\}\}$ has the additional witness $\{a, b\}$ in its square; for $X = \{a\}$ every element of $\mathrm{Why}(X)$ is its own square, and the containment would hold);
4. two conjunctive queries are $\mathbb N[X]$-equivalent iff they are isomorphic.

## Expansion

Each criterion is proved on the canonical $K$-instance of $Q_1$: its canonical database, where each atom occurrence $\alpha$ gets a variable $x_\alpha \in X$ of its own and each fact is annotated by the sum of the variables of the occurrences that yield it. The annotation of the head tuple under $Q_2$ is the sum, over all homomorphisms $g : Q_2 \to Q_1$ and all choices of one occurrence $\alpha(\beta)$ of $g(\beta)$ for each occurrence $\beta$ in $Q_2$, of the monomials $\prod_{\beta} x_{\alpha(\beta)}$, while $Q_1$ produces in particular the monomial $\prod_{\alpha} x_\alpha$ through the identity. For $\mathrm{Why}(X)$, whose elements are sets of sets of variables ordered by inclusion, $Q_1 \subseteq Q_2$ forces the set of all variables of $Q_1$ to appear among the witnesses of $Q_2$, that is, a homomorphism $Q_2 \to Q_1$ that is surjective on atoms; conversely composing such a homomorphism with any valuation of $Q_1$ gives a valuation of $Q_2$ whose product contains all factors of the product for $Q_1$, some perhaps more often, and $A \subseteq A \cdot A$ in $\mathrm{Why}(X)$, which proves containment on every instance. For $\mathbb N[X]$-equivalence, equality of the polynomials, with their coefficients, yields homomorphisms in both directions that are bijective on atom occurrences and on variables, hence an isomorphism. Decidability for unions and the remaining semirings follows from the paper's finite homomorphism criteria.

Key unstated prerequisites needed before this node is ready for formalization:

- $K$-relations, the natural preorder of a semiring and $K$-containment.
- Canonical annotated instances and the expansion of query annotations as sums over homomorphisms.
- Homomorphisms between conjunctive queries preserving the head, surjective or bijective on atom occurrences.

## Depends on

- [K-relations and positive relational algebra over a semiring](k-relations-and-positive-relational-algebra-over-a-semiring.md)
- [Chandra-Merlin containment criterion](../conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md)

## Proof depends on

- [Containment of unions of conjunctive queries over nontrivial distributive lattices is set containment](ucq-containment-over-distributive-lattices-is-set-containment.md)
- [K-relations and positive relational algebra over a semiring](k-relations-and-positive-relational-algebra-over-a-semiring.md)
- [Chandra-Merlin containment criterion](../conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md)

## Sources

- T. J. Green, "Containment of conjunctive queries on annotated relations", Theory of Computing Systems 49(2) (2011), pp. 429–459, [doi:10.1007/s00224-011-9327-6](https://doi.org/10.1007/s00224-011-9327-6) (the containment characterizations for the provenance semirings and the isomorphism characterization of N[X]-equivalence).
