# A parsing expression grammar for $a^n b^n c^n$

Let $G$ be the [parsing expression grammar](parsing-expression-grammars.md) with the three terminals $a, b, c$, the nonterminals $A, B, D$, the rules

$$A \leftarrow a A b / \varepsilon, \qquad B \leftarrow b B c / \varepsilon, \qquad D \leftarrow \&(A\,!(a / b))\;a^*\,B\;!.$$

and the start expression $D$. The last symbol of the third rule is the any-terminal expression $.$, here $a / b / c$.

1. The expression $\&(A\,!(a / b))$ matches an input $x$ if and only if $x = a^n b^n y$ for some $n \ge 0$ and some word $y$, possibly empty, that begins with neither $a$ nor $b$.
2. Let $n \ge 0$, and let $y$ be a word, possibly empty, that begins with neither $a$ nor $b$. Then $a^* B\,!.$ matches the input $a^n b^n y$ if and only if $y = c^n$.
3. The grammar $G$ recognizes $\{a^n b^n c^n \mid n \ge 0\}$.
4. There is a [parsing expression language](../../parsing-expression-languages/is-parsing-expression-language.md) over the alphabet $\{a, b, c\}$ that is not context-free.

## Remarks

See [The language $a^n b^n c^n$ is not context-free](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/non-closure-of-context-free-languages/anbncn-lang-not-is-context-free.md) for the fact that gives part 4 from part 3, and [Closure properties of parsing expression languages](closure-properties-of-parsing-expression-languages.md) for intersection, union and complement.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.4: the theorem that the parsing expression languages include non-context-free languages, with a grammar for $a^n b^n c^n$. The printed grammar uses $\&(A\,!b)$, which accepts the input $a$; the corrected predicate is written out here.
