# Root allocation in every predicate-free Greibach unfolding

Let $G$ be a context-free grammar over $\{0,1\}$ in Greibach normal form, with no empty
production, even at the start symbol. Thus each production has the form
$A_0\to a A_1\cdots A_n$ with $a\in\{0,1\}$ and $n\ge 0$. Use the two-field system
$\mathcal R_G$ of the grammar entailment, with a four-argument predicate for the start
symbol and each nonterminal occurring in a production, and the additional predicate $T$
for all nonempty binary words.

An unfolding replaces a predicate occurrence by a matching rule body, substituting the
actual arguments for its parameters and renaming the existential variables apart. A
completed unfolding is a finite unfolding with no predicate atoms left. Allocation is
syntactic: a variable is allocated if it is the source of a points-to atom or is related
to such a source by a chain of equality atoms.

For every predicate $P$ of $\mathcal R_G$, including $T$, and any variable arguments
$u,v,b_0,b_1$, every completed unfolding of

$$
P(u,v,b_0,b_1)
$$

contains a points-to atom with source $u$. The arguments need not be distinct.

Every rule of $\mathcal R_G$ is progressing and established: its body has exactly one
points-to atom, with the first head parameter as source and two fields, and every
existential variable of the rule is allocated in every completed unfolding of its body.
These universal assertions do not require a completed unfolding to exist.

## Depends on

- [Greibach normal form](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/greibach-normal-form/is-greibach-normal-form.md), here excluding the optional empty start production.
- [Entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md)
- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md)

## Proof depends on

None.

## Sources

The lemma is derived here. The [grammar entailment](entailment-problem-of-a-greibach-grammar.md)
supplies the rule scheme and names the source of the reduction (not read; unverified).
