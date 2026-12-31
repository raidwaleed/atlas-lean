# Double centraliser theorem for simple subalgebras of a central simple algebra

Let $K$ be a field and let $A$ be a central simple $K$-algebra of finite dimension, that is, an associative $K$-algebra with identity whose centre is $K$ and which is a [simple ring](../../../simple-and-semisimple-rings/simple-ring.md). Let $B$ be a $K$-subalgebra of $A$ that contains the identity of $A$ and is a simple ring, and let

$$C = C_A(B) = \{x \in A : xb = bx \text{ for all } b \in B\}$$

be its centraliser. Then:

1. $C$ is a simple ring;
2. $\dim_K B \cdot \dim_K C = \dim_K A$;
3. $C_A(C) = B$.

## Expansion

Let $S = B \otimes_K A^{\mathrm{op}}$, which acts on $A$ by $(b \otimes a) \cdot x = bxa$. The opposite algebra $A^{\mathrm{op}}$ is central simple, so $S$ is simple. The endomorphisms of $A$ that commute with all right multiplications are the left multiplications by elements of $A$, and they commute with $B$ exactly if the element lies in $C$. So $C \cong \operatorname{End}_S(A)$. Let $S \cong M_n(D)$ with a division algebra $D$ over $K$, and let $V$ be the simple $S$-module. Then $A \cong V^m$ for some $m \ge 1$, and $C$ is isomorphic to $M_m(D^{\mathrm{op}})$, which is simple. Counting dimensions gives the second claim. Applied to $C$ it shows that $C_A(C)$ has the same dimension as $B$, and $C_A(C)$ contains $B$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Pierce's book for the double centralizer theorem for simple subalgebras of a central simple algebra, compare the statement with it and give the place.

## Depends on

- [Simplicity of a ring and its two-sided ideals](../../../simple-and-semisimple-rings/simple-ring.md)

## Proof depends on

- [Tensor products with a central simple algebra are simple](../../../tensor-products-with-central-simple-algebras-are-simple.md)
- [Modules over a simple algebra are classified by their dimension](../../../../modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/modules-over-a-simple-algebra-by-dimension.md)
- [Artin–Wedderburn decomposition of a semisimple algebra](../../../simple-and-semisimple-rings/artin-wedderburn.md)
- [Matrix decomposition of the endomorphism algebra of a semisimple module](../../../../modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/endomorphism-algebra-of-a-semisimple-module.md)
- [A matrix ring over a simple ring is simple](../../../../modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/matrix-ring-over-a-simple-ring.md)

## Sources

- R. S. Pierce, *Associative Algebras*, Graduate Texts in Mathematics 88, Springer, 1982 (not read; unverified).
