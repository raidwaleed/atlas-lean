# Acyclic regular subword constraints are NEXPTIME-complete

For explicitly encoded [subword-order string constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md), in which every membership is given by a nondeterministic finite automaton and the directed dependency graph is acyclic, satisfiability is [NEXPTIME](../../complexity-classes/time-and-space-complexity-classes/nexp.md)-complete. The transducers remain arbitrary nondeterministic rational transducers of the constraint model; they are not required to be functional, deterministic, length-preserving or non-erasing.

The upper bound also holds when concatenation is used in place of shuffle, through the source's linear acyclicity-preserving translation from concatenation to shuffle. The lower bound already holds without shuffle.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

None.

## Expansion

This node still needs its proof split into the upper and lower bounds. For the upper bound, Section 6 of the full version is cited for Lemma 27: a satisfiable acyclic regular constraint has a satisfying extended assignment of exponential size, $2^{O(mk\log t)}$, where $m$ is the greatest right-hand multiplicity, $k$ the number of variables and $t$ the greatest state count among its transducers and finite automata. This state-count formula alone does not bound the explicit output words in the model defined here; how the article counts emitted words is not stated here. The decision procedure guesses an extended assignment within the bound below and verifies the memberships, transductions and subword-of-shuffle conditions.

*The bound used on this page.* In the model above one transition may emit a word of any length, so the output words are not bounded in terms of $m$, $k$ and the state counts alone. Let $s$ be the maximum of $t$ and the lengths of the words emitted on individual transitions, and take $m$, $k$ and $s$ to be at least $2$. Then the extended assignment can be chosen of size $2^{O(mk\log s)}$. The lower limit for $m$ is needed when no variable occurs on a right-hand side: there the greatest multiplicity is $0$ and the exponent would vanish, although a finite automaton with $t$ states can force a word of length $t-1$.

This form of the bound is derived here and is not taken from the source. Order the variables so that the left-hand variable of each constraint comes before the variables on its right-hand side, and shorten the values of a satisfying extended assignment in this order. Let $L$ be the greatest length of a value shortened before the current variable $y$, and $L=0$ for the first variable. In each of the at most $m$ output words of $y$, keep the letters that the left-hand value of its constraint uses, at most $L$ of them. Cut the value of $y$, together with the runs on it, between two positions at which the states of its membership automaton and of all these runs agree and between which no letter is kept. The kept letters remain, so the constraints with $y$ on the right stay satisfied; the new value is a scattered subword of the old one, so those with $y$ on the left do too. When nothing more can be cut, the value has length $n\leq(m+1)\,t^{m+1}\max(L,1)$. After the loops of $\varepsilon$-transitions without a kept letter are cut as well, each output word of $y$ has at most $s^2(n+L+1)$ letters. Over the $k$ variables this gives the stated size.

For the lower bound, the published STACS paper states that NEXPTIME-hardness already holds for regular acyclic constraints without transducers and attributes this result to the authors' LICS 2022 paper. A proof expansion should first state that transducer-free hardness result from its published source, then use the inclusion of that fragment in the model above. No further claim about the LICS proof is made here.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 3, the paragraph before Theorem 5, Theorem 6 and Remark 9; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 6 and Lemma 27 (the exponential extended-assignment bound used for the upper bound).
- C. Aiswarya, S. Mal and P. Saivasan, "On the satisfiability of context-free string constraints with subword-ordering", 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), doi:[10.1145/3531130.3533329](https://doi.org/10.1145/3531130.3533329): the transducer-free NEXPTIME-hardness result, as attributed by Section 3 of the STACS 2024 paper.
