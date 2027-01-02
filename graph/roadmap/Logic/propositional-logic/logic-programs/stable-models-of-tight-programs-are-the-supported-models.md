# Stable models of tight programs are the supported models

Let $P$ be a [tight](tight-normal-program.md) finite ground normal logic program with atoms labelled by natural numbers. A finite set of atoms is a [stable model](../../../TheoryOfComputation/np-completeness/satisfiability/stable-model-existence/is-stable-model.md) of $P$ if and only if it is a [supported model](supported-models.md) of $P$. Tightness cannot be dropped: the supported model $\{p\}$ of $p \leftarrow p$ is not stable.

## Remarks

Let $P$ be a [tight](tight-normal-program.md) finite ground normal logic program. An interpretation is a [stable model](../../../TheoryOfComputation/np-completeness/satisfiability/stable-model-existence/is-stable-model.md) of $P$ if and only if it is a [supported model](supported-models.md) of $P$. Here the atoms may form any set, and an interpretation is any set of atoms, with the same definitions of stable and supported models. Stable and supported models of $P$ consist of heads of rules of $P$, so they are finite. The finitely many atoms that occur in $P$ can be renamed injectively to natural numbers, and the renaming keeps tightness, models, reducts, least models and support. So this follows from the statement above.

## Proof sketch

(outline; not compared with the source's proof)

[Stable models are supported models](stable-models-are-supported-models.md). Conversely, let $M$ be a supported model and $\lambda$ a level mapping witnessing tightness. By induction on $\lambda(a)$, every $a \in M$ lies in the least model of the [reduct](../../../TheoryOfComputation/np-completeness/satisfiability/stable-model-existence/reduct.md) $P^M$: a supporting rule of $a$ has a positive body in $M$ of smaller levels and a negative body disjoint from $M$, so it survives in $P^M$. Hence $M$ is contained in the least model of $P^M$; and since $M$ is a model of $P$, it is a model of $P^M$, so equality holds.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Proposition 3.5 (for tight programs, answer sets are the consistent sets that are closed under the program and supported by it) and Problem 3.5.
