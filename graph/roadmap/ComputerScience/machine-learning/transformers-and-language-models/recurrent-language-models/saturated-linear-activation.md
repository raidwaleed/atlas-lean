# Saturated linear activation

For real $x$, the *saturated linear activation* is

$$
\rho(x)=\min(1,\max(0,x)).
$$

So $\rho(x)=0$ for $x\le 0$, $\rho(x)=x$ for $0\le x\le 1$, and $\rho(x)=1$ for $x\ge 1$.

See [Hidden states of a single-layer recurrent neural network](hidden-states-of-a-single-layer-rnn.md) for the recurrence in which an activation is applied to each coordinate.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, p. 2265 (saturation).
