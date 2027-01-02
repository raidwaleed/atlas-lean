# Rational single-layer recurrent neural networks

Let $\Sigma$ be a set, the *input alphabet*, and let $N$ be a set, whose elements are the *hidden neurons*. Write $A=\Sigma\cup\{\dashv\}$, where $\dashv$ is a new boundary symbol. A *rational single-layer recurrent neural network* (RNN) over $\Sigma$ with hidden neurons $N$ consists of the following rational data:

- an initial state $h_{-1}\in\mathbb Q^N$;
- a transition matrix $W\in\mathbb Q^{N\times N}$ and one bias $b_a\in\mathbb Q^N$ for each $a\in A$;
- an output matrix $E\in\mathbb Q^{A\times N}$ and a bias $d\in\mathbb Q^A$.

Each of the sets $\Sigma$ and $N$ may be empty, finite or infinite.

See [Hidden states of a single-layer recurrent neural network](hidden-states-of-a-single-layer-rnn.md).

## Remarks

Convention: where a page says nothing else about them, $\Sigma$ and $N$ are finite. The finite tables of such a network give its parameters as exact rationals (integer numerators and positive denominators) in binary. This is not part of the definition.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §2, opening conventions and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero neurons).
- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://arxiv.org/pdf/1711.05408v2), arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and recurrence).
