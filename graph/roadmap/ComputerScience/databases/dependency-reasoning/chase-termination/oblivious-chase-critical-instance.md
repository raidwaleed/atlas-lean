# One critical instance suffices for oblivious chase termination

Let $\Sigma$ be a finite relational signature and $\mathcal T$ a finite set of tuple-generating dependencies over $\Sigma$ whose atoms contain neither equality nor constants. Let $D_\Sigma$ be the instance in which each $k$-ary relation symbol is interpreted by the relation $\{a\}^k$, for one fixed element $a$. The [oblivious chase](oblivious-and-semi-oblivious-chase.md) for $\mathcal T$ terminates on every finite instance over $\Sigma$ if and only if it terminates on $D_\Sigma$.

## Proof sketch

Since $D_\Sigma$ is a finite instance over $\Sigma$, one direction is clear. For the other, let $D$ be a finite instance over $\Sigma$. Send each element of $D$ to $a$, and a Skolem term to the term in which each element of $D$ is replaced by $a$. The atoms of $\mathcal T$ contain only variables. So this map sends the facts of $D$ to facts of $D_\Sigma$, and each ground instance of a Skolemized rule to a ground instance of the same rule. Hence a derivation of an atom from $D$ becomes a derivation of its image from $D_\Sigma$, and the map keeps the depth of every term.

Let the chase on $D_\Sigma$ be finite. Then the terms in the chase on $D$ have bounded depth. They are built from the finitely many elements of $D$ with the finitely many Skolem function symbols of $\mathcal T$, so there are finitely many of them, and the chase on $D$ is finite.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", ICALP 2014, Part II, doi:10.1007/978-3-662-43951-7_25; arXiv:1401.4840v2, Section 3.1, Lemma 3, p. 6.
