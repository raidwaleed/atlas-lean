# Training neural networks with sine activations is undecidable

Let $T_{\sin}$ be the set of encodings of yes-instances of $\mathrm{NN}_{\sin}$-TRAINING. An instance specifies a finite feedforward architecture whose non-input neurons use either the identity or $\sin$, the active edges and non-input neurons, a finite set of rational input-output data points, an arithmetic cost expression, a comparison in $\{=,\le,<\}$, and a rational threshold. The question is whether there exist real weights on the active edges and real biases on the active neurons for which the sum of the costs over the data satisfies the comparison with the threshold. Inactive edges have weight $1$, and inactive non-input neurons have bias $0$.

**Theorem (Hankala, Hannula, Kontinen and Virtema).** The set $T_{\sin}$ is undecidable and belongs to $\Sigma^0_3$.

## Proof

The existential theory of the ordered real field with sine reduces to training, so its $\Sigma^0_1$-hardness under computable many-one reductions implies undecidability of training. The reduction already yields instances with all biases fixed at zero, equality to threshold zero, and sum-of-squares loss. Conversely, training reduces to the same existential theory, so its $\Sigma^0_3$ upper bound transfers to training. This is a membership bound, not a completeness claim for $\Sigma^0_3$.

The result combines two theorems of the source. Theorem 23: for every set $\tau$ of unary real functions, $\mathrm{NN}_\tau$-TRAINING is complete, under polynomial-time reductions, for the class of problems reducible to existential sentences over $(\mathbb{R}, +, \times, <, =, 0, 1)$ extended by $\tau$; the reduction goes through a flat normal form of such sentences (constraints $x = 1$, $x + y + z = 0$, $x \cdot y + 1 = 0$ and $x + f(y) = 0$) and builds a network with zero biases, a faithful non-negative cost, threshold $0$ and equality. Theorem 13: the existential theory of the reals with sine is $\Sigma^0_1$-hard and lies in $\Sigma^0_3$. Hardness holds because the natural numbers are existentially definable with sine. The proof prints $\sin(y) = 0 \wedge 4 < y < 7$, which defines $2\pi$, and $\sin(2\pi x) = 0 \wedge x \ge 0$; the latter defines the non-negative half-integers, not $\mathbb{N}$. With $\pi$ instead, $\sin(y) = 0 \wedge 3 < y < 4$ defines $\pi$ and $\sin(\pi x) = 0 \wedge x \ge 0$ defines $\mathbb{N}$, so Diophantine equations over $\mathbb{N}$ become existential sentences, and the Davis–Putnam–Robinson–Matiyasevich theorem gives $\Sigma^0_1$-hardness. The $\Sigma^0_3$ bound uses rational approximations and the effective continuity of sine. In the source's conventions (existential sentences whose atoms use only $<$, and complexity classes closed under computable reductions), the existential theory with sine without equality atoms is exactly $\Sigma^0_1$ (Theorem 13), with hardness from results of Laczkovich.

## Depends on

- [The neural network training problem](neural-network-training-problem.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Sine network training and existential sine arithmetic are equivalent](sine-training-existential-equivalence.md)
- [Existential sine arithmetic is hard for recursively enumerable sets](existential-sine-arithmetic-sigma-one-hard.md)
- [Existential sine arithmetic lies in the third arithmetical level](existential-sine-arithmetic-sigma-three.md)

## Sources

- Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema, “Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions,” AAAI 2024, <https://doi.org/10.1609/aaai.v38i11.29118>. Definition 18 (p. 8), Theorem 13 (p. 7), Theorem 23 (pp. 10–13), and Corollary 25 (p. 13) in the [2023 arXiv version](https://arxiv.org/pdf/2305.11833v1).
