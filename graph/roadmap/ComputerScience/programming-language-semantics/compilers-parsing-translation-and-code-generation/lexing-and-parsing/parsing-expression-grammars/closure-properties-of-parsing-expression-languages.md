# Closure properties of parsing expression languages

Let $G_1$ and $G_2$ be [parsing expression grammars](parsing-expression-grammars.md) over the same finite terminal alphabet $V_T$, with start expressions $e_S^1$ and $e_S^2$. Make their nonterminals disjoint, and let $G'$ be a grammar with the nonterminals and the rules of both.

1. With start expression $\&e_S^1\,e_S^2$, $G'$ recognizes $L(G_1) \cap L(G_2)$.
2. If $G_1$ is complete, then with start expression $e_S^1 / e_S^2$ it recognizes $L(G_1) \cup L(G_2)$, and with start expression $!e_S^1$ it recognizes $V_T^* \setminus L(G_1)$.
3. Completeness of $G_1$ cannot be dropped in part 2. Let $G_1$ be the grammar with the single rule $A \leftarrow A$ and start expression $A$, and let $G_2$ be any grammar over $V_T$ with start expression $\varepsilon$. Then $L(G_1) = \emptyset$ and $L(G_2) = V_T^*$, but in $G'$ neither $!A$ nor $A / \varepsilon$ handles any input. So with either of them as start expression $G'$ recognizes the empty language, while $V_T^* \setminus L(G_1) = L(G_1) \cup L(G_2) = V_T^*$.

## Remarks

See [A parsing expression grammar for $a^n b^n c^n$](a-grammar-for-anbncn.md) for a parsing expression language that is not context-free.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.4: the theorem on closure under union, intersection and complement with its proof. The completeness hypothesis for union and complement is written out here. Section 5 mentions that every grammar can be converted into a complete one, by extension of a transformation of Birman, which would give closure of the class under union and complement; that conversion is not stated here.
