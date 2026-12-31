# Formulas of intuitionistic propositional logic with truth constant

Let $L$ be a set of propositional letters. The set $\mathcal{F}_0(L)$ of *formulas* of intuitionistic propositional logic with truth constant over $L$ is given inductively by

$$
\varphi ::= p \mid \top \mid \bot \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \mid \varphi \to \varphi \qquad (p \in L).
$$

See [Natural deduction for intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md).

## Remarks

The related notion of negation, which is not part of the definition above: $\neg\varphi$ abbreviates $\varphi \to \bot$.

## Sources

- D. Baelde, *Intuitionistic Propositional Logic*, lecture notes, ENS Paris-Saclay, L3, 2018–2019, <http://lsv.ens-paris-saclay.fr/~baelde/1819/logique/nj0.pdf>: Section 1, Definition 1.1 and Figure 1 (negation derived via $\varphi \to \bot$, pp. 1–2).
- P. W. O'Hearn and D. J. Pym, "The logic of bunched implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215–244, <https://doi.org/10.2307/421090>, author copy <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf>: Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL, p. 4).
