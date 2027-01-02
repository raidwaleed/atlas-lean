# Hidden states of a single-layer recurrent neural network

Let $R$ be a [rational single-layer recurrent neural network](rational-single-layer-rnn.md) over an input alphabet $\Sigma$, finite or not, with a finite set $N$ of hidden neurons, initial state $h_{-1}$, transition matrix $W$ and biases $b_a$. Let $\rho:\mathbb R\to\mathbb R$ be any function, the *activation*, which acts on each coordinate of a vector.

Write $\Sigma^*$ for the set of finite words over $\Sigma$, including the empty word. For a word $s=s_1\cdots s_m\in\Sigma^*$, put $s_0=\dashv$ and $s_t=\dashv$ for every $t\ge m+1$, where $\dashv$ is the boundary symbol. The *hidden states* of $R$ on $s$ with activation $\rho$ are the vectors $h_{s,t}\in\mathbb R^N$, for integers $t\ge -1$, with $h_{s,-1}=h_{-1}$ and

$$
h_{s,t}=\rho(W h_{s,t-1}+b_{s_t})\qquad (t\ge 0).
$$

In particular, for $t>m$ the recursion continues with the boundary symbol.

## Remarks

A run of the network on $s$ uses the states with $t\le m$. In a *ReLU network* the activation is the [rectified linear unit](../../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md) $\rho(x)=\max(0,x)$. In the *saturated linear* variant it is the [saturated linear activation](saturated-linear-activation.md) $\rho(x)=\min(1,\max(0,x))$. This is not part of the definition.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §2, opening conventions and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation).
- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://arxiv.org/pdf/1711.05408v2), arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and recurrence).
