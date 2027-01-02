# Natural deduction for intuitionistic propositional logic with truth constant

Fix a set $L$ of propositional letters, and let $\mathcal{F}_0(L)$ be the set of [formulas of intuitionistic propositional logic with truth constant](formulas-of-intuitionistic-propositional-logic-with-top.md) over $L$. A *sequent* has the form $\Gamma \vdash \varphi$, where $\Gamma$ is a finite multiset of formulas in $\mathcal{F}_0(L)$ and $\varphi \in \mathcal{F}_0(L)$. Multiset union, which adds multiplicities, is written with a comma ($\Gamma, \Delta$ and $\Gamma, \varphi$); in $\Gamma, \varphi$ the second multiset is the singleton $[\varphi]$.

The sequent-style natural deduction system $\mathrm{NJ}_0$ is given by its derivability relation. This relation, written $\Gamma \vdash_{\mathrm{NJ}_0} \varphi$, is the least relation on sequents closed under the following rules, for all finite multisets $\Gamma$ of formulas and all formulas $\varphi, \psi, \varphi_1, \varphi_2$:

- ($\mathrm{ax}$) $\Gamma, \varphi \vdash \varphi$;
- ($\top_I$) $\Gamma \vdash \top$;
- ($\bot_E$) from $\Gamma \vdash \bot$ infer $\Gamma \vdash \varphi$;
- ($\wedge_I$) from $\Gamma \vdash \varphi_1$ and $\Gamma \vdash \varphi_2$ infer $\Gamma \vdash \varphi_1 \wedge \varphi_2$; ($\wedge_E$) from $\Gamma \vdash \varphi_1 \wedge \varphi_2$ infer $\Gamma \vdash \varphi_i$ ($i \in \{1, 2\}$);
- ($\vee_I$) from $\Gamma \vdash \varphi_i$ infer $\Gamma \vdash \varphi_1 \vee \varphi_2$ ($i \in \{1, 2\}$); ($\vee_E$) from $\Gamma \vdash \varphi_1 \vee \varphi_2$, $\Gamma, \varphi_1 \vdash \psi$ and $\Gamma, \varphi_2 \vdash \psi$ infer $\Gamma \vdash \psi$;
- ($\to_I$) from $\Gamma, \varphi \vdash \psi$ infer $\Gamma \vdash \varphi \to \psi$; ($\to_E$) from $\Gamma \vdash \varphi \to \psi$ and $\Gamma \vdash \varphi$ infer $\Gamma \vdash \psi$.

See [Derivability from a set of formulas in intuitionistic propositional logic with truth constant](derivability-from-a-set-of-formulas-with-top.md).

## Sources

- D. Baelde, *Intuitionistic Propositional Logic*, lecture notes, ENS Paris-Saclay, L3, 2018–2019, <http://lsv.ens-paris-saclay.fr/~baelde/1819/logique/nj0.pdf>: Section 1, Definition 1.1 and Figure 1 (rules of $\mathrm{NJ}_0$, with negation derived via $\varphi \to \bot$, pp. 1–2).
- P. W. O'Hearn and D. J. Pym, "The logic of bunched implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215–244, <https://doi.org/10.2307/421090>, author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf>: Section 2, paragraph Connectives (additive signature $1, \wedge, \to, \bot, \vee$ of IL, p. 4).
