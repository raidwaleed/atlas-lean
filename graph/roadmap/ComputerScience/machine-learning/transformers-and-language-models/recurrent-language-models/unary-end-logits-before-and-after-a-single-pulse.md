# Unary end logits before and after a single pulse

Consider a rational single-layer ReLU network $R$ on $\{a\}$ with a termination signal. On the word $a^m$, $m\ge 0$, the input at time zero is the boundary symbol $\dashv$. Write $h_t$ for the state after input $t$, and $s_t=h_t(i)-h_t(j)$ for the difference of the signal neurons. These neurons and the three auxiliary coordinates $x,y,z$ are all zero at time $-1$.

For $0\le t\le m$ the auxiliary updates, with $[v]_+=\max(0,v)$, are

$$x_t=[x_{t-1}+s_{t-1}]_+,\qquad y_t=[y_{t-1}+1]_+,\qquad z_t=[z_{t-1}+3x_{t-1}]_+.$$

The scores for $a$ and $\dashv$ are $y_t$ and $z_t-y_t$. Let $D_t=z_t-2y_t$ be the end score minus the letter score, and let $p_t=e^{D_t}/(1+e^{D_t})$ be the end probability. The weight is

$$R(a^m)=p_m\prod_{t=0}^{m-1}(1-p_t),$$

with the empty product equal to one. In both cases below $y_t=t+1$.

If $s_t=0$ throughout the run, then $x_t=z_t=0$ and $D_t=-2(t+1)$. In particular,

$$R(a^m)\le\frac{1}{1+e^2} < \frac{3}{25}.$$

If instead $s_t=\mathbf 1\{t=T\}$ for a fixed integer $T\ge 0$ and all $0\le t\le m$, then at every such time

$$x_t=\mathbf 1\{t\ge T+1\},\qquad z_t=3[t-T-1]_+,\qquad D_t=3[t-T-1]_+-2(t+1).$$

The formula includes words ending before the pulse. The first auxiliary coordinate responds one update after the pulse, not at $T$.

## Depends on

- [A unary recurrent network with a termination signal](unary-rnn-with-a-termination-signal.md): the initial values, updates and two scores.
- [The weighted language of a recurrent neural network](rnn-weighted-language.md): the prediction of the final marker, including on the empty word.

## Proof depends on

- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): a strict numerical bound for the end probability.

## Related topics

- [A product of unary continuation probabilities](product-of-unary-continuation-probabilities.md): the infinite product relevant to total mass, as distinct from the finite weight of a single word.

## Expansion

Separate the pulse timing in the hidden coordinates from the strict weight bound without a pulse.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*][chen2018recurrent], NAACL-HLT 2018, vol. 1, §3, Example 3, pp. 2264–2265 (not read; unverified), for the unary network, and Appendix, Lemma 14, pp. 2270–2271 (not read; unverified), for the continuation-product context. The timing and finite-word estimates are derived here.

[chen2018recurrent]: https://aclanthology.org/N18-1205.pdf
