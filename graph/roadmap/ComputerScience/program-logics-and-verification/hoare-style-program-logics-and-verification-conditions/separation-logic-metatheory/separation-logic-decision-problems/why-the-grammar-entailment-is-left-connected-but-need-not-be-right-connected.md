# Why the grammar entailment is left-connected but need not be right-connected

Let $G$ be a binary Greibach grammar with start nonterminal $S$. Every production is
$A_0\to a A_1\cdots A_n$ with $a\in\{0,1\}$ and $n\ge 0$, so no production has empty
output. Let $x,y,\hat 0,\hat 1$ be distinct variables. Use the two-field inductive rules
$\mathcal R_G$ for the nonterminals and the additional predicate $T$ for nonempty binary
words. Consider the entailment problem

$$
\hat 0\not\approx\hat 1 * T(x,y,\hat 0,\hat 1)
\;\vdash_{\mathcal R_G}\; S(x,y,\hat 0,\hat 1).
$$

For each side, start with the predicate symbols occurring on that side and close under
calls in the bodies of all rules for those symbols. A restriction on that side tests every
rule for every symbol in this closure, including the initial symbols. A rule is connected
when it progresses and the first argument of each predicate call occurs among the two
fields of its unique points-to atom. This is a test of variable names, not of the values
a store assigns to them.

The problem is progressing and established on both sides and is left-connected. The
left dependency closure is exactly $\{T\}$, and all four rules for $T$ are connected.

A production rule is connected exactly when $n\le 1$. For $n\ge 2$, the second call
starts at the fresh variable $x_2$, distinct from both fields of $(\hat a,x_1)$, where
$\hat a$ is the variable for the terminal $a$.

Consequently the problem is right-connected if and only if every production whose head
$A_0$ is reachable from $S$ has at most one nonterminal after its terminal. Reachability
includes $S$ itself and follows occurrences of nonterminals on production right-hand sides,
whether or not they derive terminal words. Right connectivity can fail, but a disconnected
rule outside this closure does not cause failure.

## Depends on

- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)
- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)

## Proof depends on

- [Root allocation in every predicate-free Greibach unfolding](root-allocation-in-every-predicate-free-greibach-unfolding.md)

## Sources

The lemma is derived here. The [grammar entailment](entailment-problem-of-a-greibach-grammar.md)
supplies the rules and the [syntactic restrictions](progressing-connected-established-entailment.md)
give the conventions. These pages name the source of the construction (not read; unverified).
