# Local preservation of the box fragment up the LCK rules

The box fragment $\mathcal L_\Box$ consists of the intuitionistic modal formulas with no occurrence of $\Diamond$ at any depth. Call a sequent $\Gamma\Rightarrow A$ diamond-free if $A$ and every formula occurrence in the antecedent $\Gamma$ belong to $\mathcal L_\Box$.

This statement is conditional on checking the full [primitive rule table of cut-free LCK](lck-derivations.md), including its antecedent conventions and side conditions. The required check is that in each rule instance either the conclusion contains $\Diamond$ or every formula occurrence in every premise is a copy or a subformula of a formula in the conclusion.

Under this condition, if the conclusion of a primitive inference is diamond-free, then every premise is diamond-free. This includes the single succedent and the whole antecedent of each premise, including any context retained or copied by the rule. For an initial sequent there are no premises to check.

## Depends on

- [Intuitionistic modal formulas and the box fragment](formula.md)
- [Cut-free derivations in LCK](lck-derivations.md), including the initial sequents and the full table of primitive rules with their context conventions and side conditions

## Proof depends on

- Closure of $\mathcal L_\Box$ under taking immediate subformulas.

## Expansion

Check every primitive rule in the LCK table from conclusion to premises. Account for all branches of the propositional rules, including the antecedent of the premise of implication-right. Track the contexts that structural and modal rules retain, split, copy or discard. For the box rule, identify the selected formulas on both sides. For each diamond rule, check whether $\Diamond$ must occur in the conclusion itself, not merely in a premise.

Distinguish primitive inferences from derived steps. For a derived step represented by a tree of primitive inferences, identify where each of its displayed premises occurs in that tree.

## Sources

For the calculus and the box fragment:

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Figure 3 (p. 286) and Corollary 6 (p. 287) (not read; unverified).

The local result is derived here subject to the rule check above.
