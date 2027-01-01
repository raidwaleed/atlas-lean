# Countably infinite subsets of infinite sets in ZF with countable choice

Work in Zermelo–Fraenkel set theory without the axiom of choice ([ZF](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)). *Countable choice* is the statement: for every sequence $(A_n)_{n \in \mathbb{N}}$ of nonempty sets there is a function $f$ on $\mathbb{N}$ with $f(n) \in A_n$ for all $n \in \mathbb{N}$. A set is *infinite* if it has no bijection with $\{0, 1, \dots, n - 1\}$ for any $n \in \mathbb{N}$.

ZF proves the following implication: if countable choice holds, then for every infinite set $X$ there is an injective map $\mathbb{N} \to X$. Hence every infinite set then has a subset that is in bijection with $\mathbb{N}$.

## Expansion

Let $X$ be infinite, and let $A_n$ be the set of the injective maps $\{0, \dots, n - 1\} \to X$. By induction on $n$, every $A_n$ is nonempty: an element of $A_n$ is not surjective, since $X$ is infinite, so it extends to an element of $A_{n + 1}$. Countable choice gives a sequence of maps $f_n \in A_n$. Write the values $f_1(0)$, $f_2(0)$, $f_2(1)$, $f_3(0)$, $f_3(1)$, $f_3(2)$ and so on in one sequence, and delete every term that has occurred before. Infinitely many terms remain, because the values of $f_n$ are $n$ different elements of $X$. The remaining sequence is an injective map $\mathbb{N} \to X$. Countable choice is used once, for the sequence $(f_n)$, and the other steps are definitions by recursion or finitely many choices. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Jech's book for infinite sets and countable subsets under the countable axiom of choice, compare the statement with it and give the place.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Finite set](../../finite-sets/finite-set.md)

## Proof depends on

None.

## Related topics

- [Choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md)

## Sources

- T. J. Jech, *The Axiom of Choice*, Studies in Logic and the Foundations of Mathematics 75, North-Holland, 1973 (not read; unverified).
