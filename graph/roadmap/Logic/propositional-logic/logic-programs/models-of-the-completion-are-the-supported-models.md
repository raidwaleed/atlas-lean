# Models of the completion are the supported models

Let $P$ be a [finite ground normal logic program](normal-logic-program.md) over a set $\alpha$ of atoms. Let $A \subseteq \alpha$ be finite and contain every atom occurring in the head or body of any rule of $P$. For any $I \subseteq \alpha$, take exactly the atoms in $I$ to be true. Then the following are equivalent:

- $I$ is an interpretation over $A$ (that is, $I \subseteq A$) and satisfies every formula of the [Clark completion](clark-completion-of-a-normal-program.md) of $P$ over $A$.
- $I$ is a [supported model](supported-models.md) of $P$: it satisfies every rule of $P$, and each atom in $I$ is the head of some rule of $P$ whose body is true in $I$.

None of $\alpha$, $A$, $P$ or $I$ is required to be nonempty.

## Proof sketch

For each $a \in A$, the completion requires that $a \in I$ if and only if some rule of $P$ with head $a$ has a true body in $I$. A body is true in $I$ exactly when all its positive atoms belong to $I$ and none of its negated atoms do. An empty body is true. If no rule has head $a$, the disjunction of bodies on the right is empty and hence false.

Suppose the first condition holds. Every rule head lies in $A$, so the right-to-left implications make $I$ a [model](models-of-a-normal-logic-program.md) of $P$: whenever a rule's body is true, so is its head. Since $I \subseteq A$, the left-to-right implications give each true atom a rule with that head and a true body.

Conversely, in a supported model every true atom is a rule head, so $I \subseteq A$. For each $a \in A$, support gives the left-to-right implication and satisfaction of every rule gives the right-to-left implication.

The proof uses [Models of a normal logic program](models-of-a-normal-logic-program.md).

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Proposition 3.19 (a model of the completion is an interpretation that is closed under the program and supported by it).
