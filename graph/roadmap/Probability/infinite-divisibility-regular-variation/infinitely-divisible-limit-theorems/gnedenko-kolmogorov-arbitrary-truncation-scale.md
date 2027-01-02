# Gnedenko-Kolmogorov criterion at an arbitrary truncation scale

Let $X_{n,1},\dots,X_{n,k_n}$ be row-wise independent real random variables
forming a uniformly asymptotically negligible array, and let $\mu$ be an
infinitely divisible law with Lévy measure $\nu$, allowing
$\nu(\{-1,1\})>0$ (for example, the Poisson law).

Choose any $\tau>0$ such that $\nu(\{-\tau,\tau\})=0$; such a $\tau$ exists
because a Lévy measure has at most countably many atoms. Let $b_\tau$ be
the drift of $\mu$ in the Lévy-Khintchine triplet
$(b_\tau,\sigma^2,\nu)$ with respect to the truncation level $\tau$.

Then there exist deterministic constants $a_n$ such that
$\sum_{k=1}^{k_n}X_{n,k}-a_n$ converges in distribution to $\mu$ if and only
if the tail conditions and the iterated truncated-variance condition of the
[unit-truncation criterion](gnedenko-kolmogorov-unit-truncation-criterion.md)
hold for $(X_{n,k})$ and $(\sigma^2,\nu)$. In that case one may take

$$
a_n=\sum_{k=1}^{k_n}E\bigl[X_{n,k}\mathbf 1\{|X_{n,k}|\le\tau\}\bigr]-b_\tau.
$$

This follows by applying the unit-truncation criterion to the rescaled array
$X_{n,k}/\tau$ and the pushforward of $\mu$ under $x\mapsto x/\tau$.

## Depends on

- [Gnedenko-Kolmogorov convergence criterion with unit truncation](gnedenko-kolmogorov-unit-truncation-criterion.md)

## Proof depends on

- [Gnedenko-Kolmogorov convergence criterion with unit truncation](gnedenko-kolmogorov-unit-truncation-criterion.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)

## Sources

- Derived here from the unit-truncation Gnedenko-Kolmogorov criterion by
  rescaling by a continuity radius $\tau>0$ of $\nu$.
