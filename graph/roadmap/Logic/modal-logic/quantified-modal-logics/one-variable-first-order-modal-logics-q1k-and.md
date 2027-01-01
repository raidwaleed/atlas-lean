# One-variable first-order modal logic Q¹K

$\mathsf{Q^1K}$ is the set of the [formulas of the one-variable fragment](formulas-of-the-one-variable-modal-fragment.md) $\varphi$ of first-order modal logic such that $\mathfrak{M}, w, d \models \varphi$ for every constant-domain model $\mathfrak{M} = (W, R, D, I)$, every $w\in W$ and every $d\in D$. Constant-domain models and truth $\mathfrak{M}, w, d \models \varphi$ are defined in [Truth of one-variable modal formulas in constant-domain models](truth-in-constant-domain-models.md). Membership $\varphi\in\mathsf{Q^1K}$ is also written $\models_{\mathsf{Q^1K}}\varphi$.

See [One-variable first-order modal logic Q¹S5](one-variable-first-order-modal-logic-q1s5.md), [Conservative extensions of one-variable modal formulas](conservative-extensions-and-uniform-interpolants/conservative-extension.md) and [Uniform interpolants of one-variable modal formulas](conservative-extensions-and-uniform-interpolants/uniform-interpolant.md).

## Remarks

The source's claims beyond the statement above. None of the first-order modal logics between $\mathsf{K}$ and $\mathsf{S5}$ with constant domains has the Craig interpolation property, even with one variable.

So in these logics an implication $\varphi\to\psi$ can be valid without having a Craig interpolant, and whether one exists is a decision problem of its own, different from validity.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as arXiv:2303.04598v4, <https://arxiv.org/abs/2303.04598v4>: Section 2 (the one-variable fragment, constant-domain models, $\mathsf{Q^1K}$ and $\mathsf{Q^1S5}$) of arXiv:2303.04598v4.
