# Global modal many-valued consequence is undecidable

Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound, and let $\mathcal F$ be any class of frames containing the class $\mathcal L$ of finite successor-path frames. There is no algorithm that, given a finite set $\Gamma$ of many-valued modal formulas and a formula $\varphi$, decides whether $\Gamma\vdash_{\mathcal F_{\mathsf A}}\varphi$. This holds already when all the input formulas use only the same three variables. In particular it holds over all safe models $K_{\mathsf A}$ and over all finite-world safe models $\omega K_{\mathsf A}$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Many-valued modal formula](modal-formula.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [Post correspondence reduces to global modal nonconsequence](pcp-global-nonentailment.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

Make the computable change of representation from word-based PCP to the base-$s$ numerical instances explicit, including the word and digit conventions. The path witness lies in every admissible frame class, and a countermodel in that class is also one over unrestricted frames. These two implications let the three-variable reduction decide PCP if the target relation is decidable.

- Define, for a nonempty finite list of dominoes with both words of every domino nonempty, over a nonempty finite alphabet whose letters are coded injectively by the digits $1,\ldots,s-1$ with $s$ one more than the alphabet size, its numerical instance $P$: each word becomes the base-$s$ number whose digits, read from the left, are the codes of its letters (not covered in Vidal, 2022, §3, before Theorem 3.2). Whether an input has this form is decidable, and the empty list has no solution. It suffices to take the [two-letter case](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md), with $a$ coded by $1$ and $b$ by $2$ in base $3$.
- Prove that the passage from such a domino list to its numerical instance is computable: start from $0$ and replace $v$ by $sv+d$ for each digit $d$ of the word (not covered in Vidal, 2022, §3, before Theorem 3.2).
- Prove that a nonempty index sequence solves such a domino list if and only if it solves its numerical instance (not covered in Vidal, 2022, §3, before Theorem 3.2). The code of a nonempty word has as many digits as the word has letters, so the concatenation of two codes is the code of the concatenated word, and different words have different codes. With empty words this fails: if $a$ is coded by $1$ and the empty word by the one-digit number $0$, the dominoes $(a,\varepsilon)$ and $(\varepsilon,a)$ in this order give $a$ on both sides, but the numbers $1\smallfrown0=s$ and $0\smallfrown1=1$.
- Prove that for every class $\mathcal F$ of frames containing $\mathcal L$, $\Gamma_P\nvdash_{\mathcal L_{\mathsf A}}\varphi_P$ implies $\Gamma_P\nvdash_{\mathcal F_{\mathsf A}}\varphi_P$ (stated without proof in Vidal, 2022, §3).
- Prove that $\Gamma_P\nvdash_{\mathcal F_{\mathsf A}}\varphi_P$ implies $\Gamma_P\nvdash_{K_{\mathsf A}}\varphi_P$ (stated without proof in Vidal, 2022, §3).
- Prove that a numerical instance $P$ has a nonempty solution if and only if $\Gamma_P\nvdash_{\mathcal F_{\mathsf A}}\varphi_P$ (stated without proof in Vidal, 2022, §3).

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Theorem 3.1 (p. 1586), with the frame and algebra hypotheses on p. 1585.
