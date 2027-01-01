# The house of an algebraic number

For an element $\alpha$ of a number field $K$ (a finite extension of $\mathbb Q$), its house is the supremum norm of the tuple $(\sigma(\alpha))_{\sigma:K\hookrightarrow\mathbb C}$. Thus it is the largest of the absolute values $|\sigma(\alpha)|$. No integrality of $\alpha$ is assumed.

## Idea

The house uses the largest coordinate rather than multiplying the coordinates. In particular one large conjugate is not offset by a small one.

## Statements

- [Measuring an element by its largest complex conjugate](measuring-an-element-by-its-largest-complex-conj.md) — `NumberField.house`.

## In Mathlib

- [`NumberField.house_eq_sup'`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/NumberField/House.lean#L46 "NumberField.house_eq_sup'") — maximum formula over complex embeddings.
