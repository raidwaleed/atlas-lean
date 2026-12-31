# The box defined from the binary diamond

In the language $\mathcal L$ of [associative normal modal logic](../associative-normal-modal-logic.md), let $\varphi$ be a [formula](../formula-2.md) built from the propositional variables $p_0, p_1, \dots$ by $\bot$, $\neg$, $\vee$ and the [binary diamond](../binary-diamond.md) $\circ$. Write $\top = \neg\bot$ and $\chi \wedge \theta = \neg(\neg\chi \vee \neg\theta)$, and let $\hookrightarrow$ and $\hookleftarrow$ be the [right hooked arrow](right-hooked-arrow.md) and the [left hooked arrow](left-hooked-arrow.md). The *box* is the formula

$$
\Box\varphi = (\top \hookrightarrow \varphi) \wedge \big((\varphi \hookleftarrow \top) \wedge ([\top \hookrightarrow \varphi] \hookleftarrow \top)\big).
$$

## Remarks

The source's claims beyond the statement above. Definition 2.1 (p. 3) leaves $\top$ and $\wedge$ to their usual definitions, and Remark 4.2 (p. 14) writes $\Box\varphi$ as a conjunction of three formulas without fixing its bracketing. The page adds the readings of $\top$ and $\wedge$ above and the bracketing of the conjunction in $\Box\varphi$.

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.1, p. 3; Section 4, Remark 4.2, p. 14.
