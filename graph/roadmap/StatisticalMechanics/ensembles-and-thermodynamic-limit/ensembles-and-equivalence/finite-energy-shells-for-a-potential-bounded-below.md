# Liouville measure of energy shells: bounded region, potential bounded below

Let $d\ge1$ and $N\ge1$ be integers, let $\Lambda\subset\mathbb R^d$ be a bounded Borel set, and let $h>0$. Let $m_1,\ldots,m_N>0$, let $U:\Lambda^N\to\mathbb R$ be a Borel function that is bounded below, and let

$$
H(x,p)=\sum_{i=1}^N\frac{|p_i|^2}{2m_i}+U(x),\qquad (x,p)\in\Lambda^N\times\mathbb R^{dN}.
$$

Then for all real $V>0$, $u$ and $\delta>0$ the energy shell $\{(x,p):|H(x,p)/V-u|\le\delta\}$ has finite [corrected Liouville measure](corrected-liouville-measure.md) $(N!\,h^{dN})^{-1}dx\,dp$.

## Depends on

- [Corrected Liouville measure of a classical particle system](corrected-liouville-measure.md)

## Proof depends on

None.

## Proof sketch

Let $B\ge0$ with $U\ge-B$, let $m=\max_im_i$ and $E=V(u+\delta)$. On the shell $H\le E$, so $|p|^2\le2m(E+B)$. The shell is therefore empty or contained in the product of $\Lambda^N$ with a closed ball in $\mathbb R^{dN}$, which has finite measure because $\Lambda$ is bounded.

## Related topics

- [Microcanonical energy-shell measure and Boltzmann entropy density](microcanonical-phase-space-and-boltzmann-entropy.md): a shell of positive finite measure carries a microcanonical probability measure.
- [Sigma-finiteness and total mass of the corrected Liouville measure](mass-of-the-corrected-liouville-measure.md)
