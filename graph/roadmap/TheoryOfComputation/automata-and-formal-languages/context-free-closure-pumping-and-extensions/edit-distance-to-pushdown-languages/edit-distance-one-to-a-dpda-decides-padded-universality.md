# Edit distance at most one to a deterministic pushdown automaton decides universality on padded words

Let the padded words $R_\Gamma$ be as on the page on [universality on padded words](universality-of-nearly-deterministic-pushdown-automata-on-padded-words.md), and code alphabets, automata and sets of transitions by natural numbers as on the page on [universality on nonempty words](universality-of-nearly-deterministic-pushdown-automata.md); *computable* refers to these codes. There is one computable map that sends each input $(\Gamma, \diamond, A, \delta_1, \delta_2)$ of the padded problem, that is, an alphabet $\Gamma$, a letter $\diamond \notin \Gamma$ and a [nearly-deterministic pushdown automaton](nearly-deterministic-pushdown-automata.md) $A$ over $\Gamma \cup \{\diamond\}$ with $L(A) \subseteq R_\Gamma$, given together with sets $\delta_1$ and $\delta_2$ as in the definition, to a deterministic pushdown automaton $A'$ over a finite alphabet $\Sigma' \supseteq \Gamma \cup \{\diamond\}$, in the model of the page on [edit distance between languages](edit-distance-between-languages.md), such that

$$
L(A) = R_\Gamma \quad\text{if and only if}\quad \mathrm{ed}(R_\Gamma, L(A')) \le 1,
$$

where the edit distance from $R_\Gamma$ to $L(A')$ is taken over $\Sigma'$.

## Remarks

**The construction and why it works.** Derived here, beyond the statement above. The reduction adds index letters $1, \dots, |\delta_2|$ outside $\Gamma \cup \{\diamond\}$ and builds a deterministic pushdown automaton $A'$ that reads letters of $\Gamma \cup \{\diamond\}$ with the transitions of $\delta_1$ that are not in $\delta_2$, and reads the index letter $i$ followed by the letter of the $i$-th transition of $\delta_2$ by taking that transition. A transition in both sets is read only with its index, because a step that uses it is a $\delta_2$-step. After an index letter, $A'$ waits in a state that is not final, with its stack unchanged; every other move leads to a rejecting sink. So $L(A')$ consists of the words of $L(A)$ with the index of the $\delta_2$ transition of an accepting run inserted just before the position where the run takes it, and every word of $L(A')$ has exactly one index letter. Hence no word of $R_\Gamma$ lies in $L(A')$, and $R_\Gamma \subseteq L(A)$ gives $\mathrm{ed}(R_\Gamma, L(A')) \le 1$. Conversely, if $w \in R_\Gamma$ is at distance $1$ from some $u \in L(A')$, the edit creates the index letter of $u$. If it is an insertion, deleting the index letter from $u$ gives both $w$ and a word of $L(A)$, so $w \in L(A)$. If it is a substitution, deleting the index letter from $u$ gives a word of $L(A) \subseteq R_\Gamma$ of even length, which is impossible. So $A$ accepts all of $R_\Gamma$ iff $\mathrm{ed}(R_\Gamma, L(A')) \le 1$, and $R_\Gamma$ is recognized by a DFA.

**Why the index letter is inserted.** The source substitutes the index letter for the letter it marks instead of inserting it; that loses the marked letter. Take $\Gamma = \{a, b\}$, the initial state $s$, the only final state $f$ and a stack that is never used, with $\delta_2 = \{s \xrightarrow{b} f\}$ and, in $\delta_1$, the transitions $f \xrightarrow{\diamond} g$, $g \xrightarrow{a} f$ and $g \xrightarrow{b} f$, while every other move of $\delta_1$ leads to a rejecting sink. Then $A$ rejects every word of $R_\Gamma$ that starts with $a$, yet each such word, like those that start with $b$, is one substitution away from a word of the deterministic automaton built by substitution.

## Depends on

- [Edit distance from one language to another](edit-distance-between-languages.md), for deterministic pushdown automata and the edit distance between languages
- [Nearly-deterministic pushdown automata](nearly-deterministic-pushdown-automata.md)
- [Universality of nearly-deterministic pushdown automata on padded words is undecidable](universality-of-nearly-deterministic-pushdown-automata-on-padded-words.md), for the padded words $R_\Gamma$
- [Universality of nearly-deterministic pushdown automata on nonempty words is undecidable](universality-of-nearly-deterministic-pushdown-automata.md), for the coding of inputs

## Proof depends on

None.

## Expansion

The modification of the source's construction and the proof are derived here. A good expansion links a source that gives this reduction, or states the steps of the proof given in the commit message that added this page as pages of their own and links them under Proof depends on.

## Sources

- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen and Jan Otop, "Edit Distance for Pushdown Automata", *Logical Methods in Computer Science* 13(3), 2017, paper 23, doi:[10.23638/LMCS-13(3:23)2017](https://doi.org/10.23638/LMCS-13(3:23)2017), read as arXiv:1504.08259v4 ([arXiv](https://arxiv.org/abs/1504.08259v4)), which is the typeset article, with its page numbers. It supplies the base construction, from the argument for Lemma 3.8 (pp. 10–11), which the argument for Proposition 4 (p. 22) reuses: a deterministic automaton with one index letter for each transition of $\delta_2$, read in place of the letter that this transition reads. The modification, in which the index letter is read in addition to that letter, and the proof are derived here.
