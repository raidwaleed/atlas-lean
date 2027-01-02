# Two successive mutations compared with one

Let $\mathbb P$ be a [coefficient semifield](coefficient-semifields.md) and $S=\mathbb Z_{\ge0}[\mathbb P]$. Let $(\mathbf x,\mathbf y,B)$ be a [labeled seed](labeled-seed-data-over-a-coefficient-semifield.md) of rank $N$ with $B=(b_{ij})$ skew-symmetrizable, and let $a\ne b$ be two directions. Let $w$ be the new entry at the place $b$ after the mutation of this seed in direction $b$. Let $u$ be the entry at the place $b$ after the mutation in direction $a$, followed by the mutation in direction $b$. Put $r=|b_{ab}|$ and $s=|b_{ba}|$; both are $0$ or both are positive.

1. If $r=0$, then $u=w$.
2. If $r\ge1$, then

    $$
    u=m\,w+x_b^{\,s-1}F,\qquad m=\kappa\,x_a^{-r}\prod_{i\ne a,b}x_i^{m_i},
    $$

    where $\kappa\in\mathbb P$, the $m_i$ are nonnegative integers, and $F$ is a finite sum of terms $\lambda\,x_a^{-r}\prod_{i\ne a}x_i^{n_i}$ with $\lambda\in S$ and nonnegative integers $n_i$.

So $u$ is a sum of two parts with coefficients in $S$. The first is linear in $w$ and does not contain $x_b$ otherwise. The second has no negative power of $x_b$. In both parts $x_a$ is the only variable with a negative exponent, apart from the denominator $x_b$ of $w$.

## Depends on

- [Coefficient semifields and geometric type](coefficient-semifields.md)
- [Labeled seed data over a coefficient semifield](labeled-seed-data-over-a-coefficient-semifield.md)
- [Mutation of a labeled seed with coefficients](mutation-of-a-labeled-seed-with-coefficients.md)
- [Skew-symmetrizable integer matrix](../is-skew-symmetrizable.md)

## Proof depends on

- [Matrix mutation](../matrix-mutation.md)
- [Binomial theorem in a commutative semiring](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md), for the expansion of the powers with nonnegative integer binomial coefficients in $S$

## Expansion

Find a place in the literature for this comparison, or keep it as a derived step. The cited article is not known to state it in this form.

## Sources

- Kyungyong Lee and Ralf Schiffler, *Positivity for cluster algebras*, *Annals of Mathematics* (2) **182** (2015), no. 1, 73–125, doi:10.4007/annals.2015.182.1.2, in the numbering of arXiv:1306.2415v3, Theorem 4.1, pp. 14–15, and §5, p. 16 (not read; unverified): background, for the four summands and the induction on the length of the path.
- The statement in this form and its proof are derived here.
