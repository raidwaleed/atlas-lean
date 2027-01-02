# Extension of a valuation in a general frame

Let $\mathbb{F} = (X, R, A)$ be a [general frame](general-frames-for-tense-logic.md), with the maps $R[\cdot]$ and $R^{-1}[\cdot]$ on subsets of $X$ defined there. A *valuation* in $\mathbb{F}$ is a map $V$ from the propositional variables to $A$. It extends to the set $\mathcal{L}_t$ of all formulas of the [tense language](../normal-extensions-of-transitive-tense-logic.md) by $V(\bot) = \varnothing$, $V(\neg\varphi) = X \setminus V(\varphi)$, $V(\varphi \vee \psi) = V(\varphi) \cup V(\psi)$ and

$$
V(\Diamond\varphi) = R^{-1}[V(\varphi)], \qquad V(\blacklozenge\varphi) = R[V(\varphi)].
$$

With $\varphi \wedge \psi = \neg(\neg\varphi \vee \neg\psi)$, $\varphi \to \psi = \neg\varphi \vee \psi$, $\Box\varphi = \neg\Diamond\neg\varphi$ and $\blacksquare\varphi = \neg\blacklozenge\neg\varphi$, it follows that $V(\varphi \wedge \psi) = V(\varphi) \cap V(\psi)$, $V(\varphi \to \psi) = (X \setminus V(\varphi)) \cup V(\psi)$,

$$
V(\Box\varphi) = X \setminus R^{-1}[X \setminus V(\varphi)], \qquad V(\blacksquare\varphi) = X \setminus R[X \setminus V(\varphi)].
$$

## Remarks

The extension takes values in $A$: $V(\varphi) \in A$ for every formula $\varphi$, since $A$ contains $\varnothing$ and the values of $V$ at the propositional variables and is closed under complement, union and the maps $R[\cdot]$ and $R^{-1}[\cdot]$. This is not part of the formal statement.

The source's claims beyond the statement above. On p. 192 the source defines a model as a pair $\mathfrak{M} = (\mathbb{F}, V)$ of some $\mathbb{F} \in \mathsf{GFr}$ and a valuation $V : \mathrm{Prop} \to A$ in $\mathbb{F}$, extended to $V : \mathscr{L}_t \to A$ in the standard way, with $V(\blacklozenge\varphi) = R[V(\varphi)]$ and $V(\Box\varphi) := X \setminus R^{-1}[X \setminus V(\varphi)]$; it takes $\mathfrak{M}, x \models \varphi$, $\mathbb{F}, x \models \varphi$, $\mathbb{F} \models \varphi$ and $\mathbb{F} \models \Sigma$ in their standard senses.

For tense logics the source writes $\mathscr{L}_t$ for the language, $\Box$ for $\Box_0$ and $\blacksquare$ for $\Box_1$ (p. 191).

The related notion of satisfaction at a point, which is not part of the definition above: a point $x \in X$ satisfies $\varphi$ under $V$ if $x \in V(\varphi)$.

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, pp. 191–192 (valuations).
