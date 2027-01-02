# Conservative extensions of one-variable modal formulas

Let $L$ be a set of [formulas of the one-variable fragment](../formulas-of-the-one-variable-modal-fragment.md) of first-order modal logic, for example [$\mathsf{Q^1K}$](../one-variable-first-order-modal-logics-q1k-and.md) or [$\mathsf{Q^1S5}$](../one-variable-first-order-modal-logic-q1s5.md). Write $\models_L\varphi$ for $\varphi\in L$, $\varphi\to\psi$ for $\neg(\varphi\wedge\neg\psi)$ and $\mathrm{sig}(\varphi)$ for the [signature](../signature-of-a-one-variable-modal-formula.md) of $\varphi$.

For formulas $\varphi$ and $\psi$, $\varphi$ is called an *$L$-conservative extension* of $\psi$ when

- $\models_L\varphi\to\psi$, and
- for every formula $\chi$ with $\mathrm{sig}(\chi)\subseteq\mathrm{sig}(\psi)$, $\models_L\varphi\to\chi$ implies $\models_L\psi\to\chi$.

See [Strong conservative extensions of one-variable modal formulas](strong-conservative-extension.md) and [Conservative extension problem for one-variable modal formulas](conservative-extension-problem.md).

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; arXiv:2303.04598v4, <https://arxiv.org/abs/2303.04598v4>: Section 3 (conservative extensions).
