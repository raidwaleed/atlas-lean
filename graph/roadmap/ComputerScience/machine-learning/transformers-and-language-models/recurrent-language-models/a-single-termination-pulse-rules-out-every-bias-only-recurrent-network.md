# A single termination pulse rules out every bias-only recurrent network

Given the finite tables of a rational single-layer ReLU network $R$ over a finite alphabet
$\Sigma$ and an integer $k\ge 0$, it is undecidable whether some rational single-layer ReLU
network $S$ over the same alphabet has at most $k$ hidden neurons and satisfies

$$
R(s)=S(s)\qquad\text{for every }s\in\Sigma^*.
$$

The comparison is of real word weights, including the weight of the empty word, not of
hidden states. The problem remains undecidable with $\Sigma=\{a\}$ and $k=0$.

More precisely, from the finite description of a deterministic single-tape Turing machine
$M$ one can compute the rational tables of a unary network $R_M$ with the following property.
For each word $s$ and each $0\le t\le |s|$, its scores for $a$ and the boundary marker
$\dashv$ are

$$
z_{s,t}(a)=0,\qquad z_{s,t}(\dashv)=h_{s,t}(i)-h_{s,t}(j),
$$

where $h_{s,t}$ is the hidden state and $i,j$ are two distinguished neurons. If $M$ never
halts on empty input, the difference is always zero. Otherwise it is one at a single time
$T\ge 0$ independent of $s$ and zero at all other times, restricted to the times reached
by $s$. A pulse at $T=0$ affects the prediction for the empty word.

There exists a rational single-layer ReLU network with no hidden neurons over $\{a\}$ that
matches $R_M$ on every finite word if and only if $M$ never halts on empty input. The two
output biases of the candidate network need not be equal.

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Hidden states of a single-layer recurrent neural network](hidden-states-of-a-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A pair of ReLU neurons signals the halting time](relu-rnn-halting-signal.md), in the effective form that computes the finite rational tables and the two neuron indices from the machine description.
- [Finite unary word weights recover each conditional end probability](finite-unary-word-weights-recover-each-conditional-end-probability.md)
- [Empty-input halting in the recurrent network reductions](empty-input-halting-in-rnn-reductions.md)

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight,
  [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf),
  NAACL-HLT 2018, vol. 1, §2, Definitions 1 and 2, p. 2262 (not read; unverified), for the output conventions,
  §5, proof of Theorem 12, p. 2269 (not read; unverified), for the unary setting, and
  §6, minimization problem and Theorem 13, p. 2269 (not read; unverified), for the minimization convention.
- The criterion for matching a network with no hidden neurons and the resulting undecidability statement are derived here.
