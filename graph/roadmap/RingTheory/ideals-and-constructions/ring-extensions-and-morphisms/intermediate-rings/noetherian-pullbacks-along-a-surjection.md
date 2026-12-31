# Noetherian pullbacks of commutative rings along a surjection

Let $\alpha \colon A \to C$ and $\beta \colon B \to C$ be homomorphisms of commutative rings with identity, with $\beta$ surjective, and let

$$D = A \times_C B = \{ (a, b) \in A \times B : \alpha(a) = \beta(b) \}$$

be their pullback, a subring of $A \times B$. Let $K = \ker \beta$. Then $\{0\} \times K$ is the kernel of the surjective projection $D \to A$.

1. The ring $D$ is Noetherian if and only if $A$ is a Noetherian ring and the ideal $\{0\} \times K$ is a Noetherian $D$-module.
2. If $A$ and $B$ are Noetherian rings and $C$ is a finitely generated $A$-module through $\alpha$, then $D$ is Noetherian.
3. Suppose that $K$ contains an element $t$ such that multiplication by $t$ is injective on $B$. If $D$ is Noetherian, then $A$ and $B$ are Noetherian rings and $C$ is a finitely generated $A$-module through $\alpha$.

## Expansion

The first item is the criterion for Noetherian modules, applied to the $D$-module $D$ and its submodule $\{0\} \times K$, with quotient $A$. For the other two, let $D' = \{ b \in B : \beta(b) \in \alpha(A) \}$, the image of $D$ in $B$, which contains $K$. In the second item, preimages in $B$ of generators of $C$ over $A$, together with $1$, generate $B$ as a $D'$-module. So $D'$ is Noetherian by the Eakin–Nagata theorem, and $D$ is a submodule of the Noetherian $D$-module $A \times D'$. In the third item, $D'$ is a quotient of $D$, hence Noetherian, and $B$ is isomorphic as a $D'$-module to $tB$, which is an ideal of $D'$. So $B$ and its quotient $C$ are finitely generated $D'$-modules, and $D'$ acts on $C$ through the ring $\alpha(A)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of D'Anna, Finocchiaro and Fontana for pullbacks that are Noetherian, compare the statement and its assumptions with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The pullback subring of two ring homomorphisms](../../../local-rings/local-rings-and-residue-fields/subring-of-compatible-pairs.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [The submodule and quotient criterion for a Noetherian module](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/submodule-quotient-criterion.md)
- [A finite product of Noetherian left modules is Noetherian](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/finite-direct-sums.md)
- [A quotient of a Noetherian ring is Noetherian](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-rings.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Eakin–Nagata theorem](../../../modules/eakin-nagata.md)

## Sources

- M. D'Anna, C. A. Finocchiaro and M. Fontana, *Amalgamated algebras along an ideal*, in *Commutative Algebra and its Applications*, Walter de Gruyter, 2009, 155–172 (not read; unverified).
