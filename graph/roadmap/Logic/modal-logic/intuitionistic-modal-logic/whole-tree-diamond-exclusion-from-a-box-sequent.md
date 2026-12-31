# Whole tree diamond exclusion from a box sequent

Let $\mathcal L_\Box$ be the fragment of the intuitionistic modal language with no occurrence of $\Diamond$ at any depth. Let $\mathcal D$ be a finite cut-free LCK derivation with end sequent $\Gamma\Rightarrow A$. Suppose that $A$ and every formula occurrence in $\Gamma$ belong to $\mathcal L_\Box$.

The following conclusion is conditional on the [full primitive LCK rule table](lck-derivations.md) passing the rule check required by the local preservation lemma. Under that condition, at every node of $\mathcal D$, including its root and all its leaves, the single succedent and every formula occurrence in the antecedent belong to $\mathcal L_\Box$. This holds for the given derivation, not just for some derivation of its end sequent.

Under the same rule-table condition, for a derivation of $\Rightarrow A$ it suffices that $A\in\mathcal L_\Box$. Only the end sequent is required to have empty antecedent in this case.

## Depends on

- [Intuitionistic modal formulas and the box fragment](formula.md)
- [Cut-free derivations in LCK](lck-derivations.md), with the full primitive rule table and its conventions for antecedents and immediate subderivations

## Proof depends on

- [Local preservation of the box fragment up the LCK rules](local-preservation-of-the-box-fragment-up-the-lck-rules.md) for every primitive inference in the tree

## Sources

For the calculus and the box fragment:

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Figure 3 (p. 286) and Corollary 6 (p. 287) (not read; unverified).

The whole-tree result is derived here from the local preservation lemma.
