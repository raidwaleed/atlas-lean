# Finite test sets for languages of words

For a set $A$ let $A^*$ be the free monoid of all finite words over $A$, the empty word included. A morphism $f \colon A^* \to B^*$ is a map with $f(uv) = f(u) f(v)$ for all $u, v \in A^*$; it may send letters to the empty word.

Let $A$ be a finite set and let $L \subseteq A^*$ be any set of words. Then $L$ has a finite subset $T$ with the following property: for every set $B$ and any two morphisms $f, g \colon A^* \to B^*$, if $f(w) = g(w)$ for every $w \in T$, then $f(w) = g(w)$ for every $w \in L$.

## Expansion

Let $A'$ be a disjoint copy of $A$, and for a word $w$ over $A$ let $w'$ be its copy over $A'$. Take the elements of $A \cup A'$ as unknowns, and consider the system of all equations $w = w'$ with $w \in L$. By the compactness property of free monoids it has a finite subsystem, given by a finite set $T \subseteq L$, that has the same solutions in the free monoid over the alphabet $\mathbb{N}$. Two morphisms $f$ and $g$ from $A^*$ to $B^*$ use only finitely many letters of $B$, and an injective renaming of these letters lets us assume that they are natural numbers. The two morphisms together define one morphism on the words over $A \cup A'$, with the value $f(a)$ at $a$ and the value $g(a)$ at the copy of $a$. It solves the equation $w = w'$ if and only if $f(w) = g(w)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Albert and Lawrence for the conjecture of Ehrenfeucht on test sets, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Compactness property of free monoids](../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/compactness-property-of-free-monoids.md)

## Sources

- M. H. Albert and J. Lawrence, "A proof of Ehrenfeucht's conjecture", *Theoretical Computer Science* 41 (1985), 121–123 (not read; unverified).
