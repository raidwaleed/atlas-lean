# Finite unary word weights recover each conditional end probability

Let $R$ be a rational single-layer ReLU network over $\{a\}$ with boundary marker $\dashv$.
After the initial marker and $t$ copies of $a$, let $q_t$ be the softmax probability that the
next symbol is $\dashv$. Write $w_n=R(a^n)$ for the weight of the word of length $n$.
For every integer $n\ge 0$, we have $0 < q_n < 1$ and

$$
w_n=q_n\prod_{0\le t < n}(1-q_t),\qquad
q_n=\frac{w_n}{1-\sum_{0\le t < n}w_t}.
$$

The denominator is positive. At $n=0$ the product is one and the sum is zero, so $q_0$ is
the weight of the empty word. The identities do not require the finite words to have total
weight one.

If $R$ has no hidden neurons, its two rational output biases $d_a$ and $d_{\dashv}$ need not
be equal. For every $n\ge 0$,

$$
q_n=q=\frac{\exp(d_{\dashv})}{\exp(d_a)+\exp(d_{\dashv})},\qquad w_n=q(1-q)^n.
$$

## Depends on

- [Rational single-layer recurrent neural networks](rational-single-layer-rnn.md)
- [Hidden states of a single-layer recurrent neural network](hidden-states-of-a-single-layer-rnn.md)
- [The weighted language of a recurrent neural network](rnn-weighted-language.md)
- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Proof depends on

None.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight,
  [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf),
  NAACL-HLT 2018, vol. 1, §2, Definitions 1 and 2, p. 2262 (not read; unverified), for the output bias and softmax conventions.
- The recovery formula and the weights for a network with no hidden neurons are derived here.
