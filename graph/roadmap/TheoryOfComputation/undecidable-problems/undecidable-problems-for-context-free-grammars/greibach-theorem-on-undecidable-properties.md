# Greibach's theorem on properties of context-free languages

Let $\Gamma$ be a finite alphabet, and let $\mathcal P$ be a set of [context-free languages](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) over $\Gamma$ such that

1. every [regular language](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) over $\Gamma$ belongs to $\mathcal P$,
2. some context-free language over $\Gamma$ does not belong to $\mathcal P$, and
3. for every $L \in \mathcal P$ and every letter $a \in \Gamma$, the quotient $L / a = \{ w \in \Gamma^* : wa \in L \}$ belongs to $\mathcal P$.

Then there is no algorithm that decides, for a context-free grammar $G$ over $\Gamma$, whether the language of $G$ belongs to $\mathcal P$.

## Expansion

Condition 2 gives a context-free language $L_0$ over $\Gamma$ that is not in $\mathcal P$. It is not regular, so $\Gamma$ has at least two letters. Let $\Sigma$ be a finite alphabet for which it is undecidable whether a context-free grammar generates all words over $\Sigma$. Choose a separator $\#$ outside $\Sigma$ and an injective code $h$ of the letters in $\Sigma \cup \{\#\}$ by words over $\Gamma$ of one common length, extended to words. For a grammar $G$ over $\Sigma$ consider

$$L_1 = L_0 \, h(\#) \, h(\Sigma^*) \; \cup \; \Gamma^* \, h(\#) \, h(L(G)).$$

A grammar for $L_1$ can be computed from $G$. If $L(G) = \Sigma^*$, then $L_1 = \Gamma^* h(\#) h(\Sigma^*)$ is regular and belongs to $\mathcal P$. If a word $v \in \Sigma^*$ is not in $L(G)$, removing the suffix $h(\#) h(v)$, letter by letter, from the words of $L_1$ that end with it leaves $L_0$, as the code can be read from the right in one way only; by condition 3, $L_1$ does not belong to $\mathcal P$. So an algorithm for $\mathcal P$ would decide the first problem. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Greibach's article and in the book of Hopcroft and Ullman for the theorem on undecidable properties, compare the statement with it, in particular the class of languages, the alphabet and the closure under quotients, and give the place.

## Depends on

- [Context-free languages](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Regular languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Whether a context-free grammar generates every word is undecidable](exists-not-tm2-decidable-univ.md)

## Related topics

- [Regularity of context-free languages is undecidable](../regularity-problem-for-context-free-languages/exists-not-tm2-decidable-is-regular.md)

## Sources

- S. Greibach, "A note on undecidable properties of formal languages", *Mathematical Systems Theory* 2 (1968), 1–6 (not read; unverified).
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979 (not read; unverified).
