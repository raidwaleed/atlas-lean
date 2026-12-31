# General frames for tense logic

A *general frame* is a triple $\mathbb{F} = (X, R, A)$ of a nonempty set $X$, a binary relation $R$ on $X$ and a set $A$ of subsets of $X$ such that $\varnothing \in A$ and $A$ is closed under complement, finite intersection and finite union in $X$ and under the maps $R[\cdot]$ and $R^{-1}[\cdot]$, where, for $Y \subseteq X$,

$$
R[Y] = \{x \in X : Ryx \text{ for some } y \in Y\}, \qquad R^{-1}[Y] = \{x \in X : Rxy \text{ for some } y \in Y\}.
$$

See [Extension of a valuation in a general frame](extension-of-a-valuation-in-a-general-frame.md), [Validity in a general frame](validity-in-a-general-frame.md) and [Kripke frames as general frames](kripke-frames-as-general-frames.md).

## Remarks

The source's claims beyond the statement above. On p. 191 the source defines a general frame as a triple $\mathbb{F} = (X, R, A)$ of a non-empty set $X$, a binary relation $R$ on $X$ and a family $A \subseteq \mathscr{P}(X)$ that (i) contains $\varnothing$ and (ii) is closed under the Boolean operations of $\mathscr{P}(X)$ and under $R[\cdot]$ and $R^{-1}[\cdot]$, with $R[Y] := \{x \in X : \exists y \in Y (Ryx)\}$ and $R^{-1}[Y] := \{x \in X : \exists y \in Y (Rxy)\}$ for $Y \subseteq X$. A Kripke frame $\mathfrak{F}$ is then a general frame $(X, R, \mathscr{P}(X))$, which the source shortens to $(X, R)$.

## Sources

- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 2.1, p. 191 (general frames).
