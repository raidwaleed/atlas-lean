# Schrödinger representation of the Weyl relations

Fix $n\ge1$ and let $L^2(\mathbb{R}^n)$ be the Hilbert space of square-integrable complex functions on $\mathbb{R}^n$ with Lebesgue measure. For $a,b\in\mathbb{R}^n$ let $U_S(a)$ be translation by $a$ and $V_S(b)$ modulation by $b$: for $\psi\in L^2(\mathbb{R}^n)$ and almost every $x\in\mathbb{R}^n$,

$$
(U_S(a)\psi)(x)=\psi(x-a),\qquad(V_S(b)\psi)(x)=e^{ib\cdot x}\psi(x).
$$

The *Schrödinger representation* is the pair $(U_S,V_S)$. It is a representation of the Weyl relations for $n$ degrees of freedom on $L^2(\mathbb{R}^n)$: $U_S$ and $V_S$ are strongly continuous unitary representations of the additive group $\mathbb{R}^n$, and $U_S(a)V_S(b)=e^{-ia\cdot b}\,V_S(b)U_S(a)$ for all $a,b\in\mathbb{R}^n$.

## Depends on

- [Representation of the Weyl relations](representation-of-the-weyl-relations.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Integrating the pointwise inner product](../../../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Translation, modulation, and time-frequency shift operators](../../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): $U_S(a)=T_a$ and $V_S(b)=M_{b/(2\pi)}$.

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](../../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md), for unitarity and strong continuity.
- [Heisenberg commutation relations and Fourier intertwining](../../../../../harmonic-analysis/time-frequency-representations/heisenberg-commutation-relations.md)

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.1, the translation and modulation operators and (4.1), for $L=\mathbb{R}^n$; there $V_S(b)$ is $M_{b/(2\pi)}$.
- Jan Dereziński, "Introduction to Representations of the Canonical Commutation and Anticommutation Relations", in *Large Coulomb Systems*, Lecture Notes in Physics 695, Springer, 2006, 63–143, cited from Preprint ESI 1741 (2005), §3.2, Theorem 3, where the representation is written $(\eta,q)\mapsto e^{i(\eta x+qD)}$ with $D=-i\nabla$: modulation comes first, and $e^{iqD}$ is translation by $-q$.
