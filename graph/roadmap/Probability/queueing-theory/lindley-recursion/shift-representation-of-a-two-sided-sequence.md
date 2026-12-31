# Shift representation of a two-sided sequence of real random variables

Let $(X_i)_{i\in\mathbb Z}$ be real-valued random variables on a common probability space. Write $E=\mathbb R^{\mathbb Z}$ with its product Borel sigma-algebra, and let $\mu$ be the law of the measurable path $(X_i)_{i\in\mathbb Z}$ on $E$. Then:

- On $(E,\mu)$ the coordinate random variables $z\mapsto z_i$, $i\in\mathbb Z$, have joint law $\mu$, which is the joint law of $(X_i)_{i\in\mathbb Z}$.
- The left shift $\theta:E\to E$, $(\theta z)_i=z_{i+1}$ for $i\in\mathbb Z$, is measurable and invertible, and its inverse is measurable and given by $(\theta^{-1}z)_i=z_{i-1}$ for $i\in\mathbb Z$.
- With $f(z)=z_0$, every $z\in E$ and every $i\in\mathbb Z$ satisfy

    $$
    z_i=f(\theta^i z),
    $$

    where $\theta^0$ is the identity and, for $i<0$, $\theta^i$ is the $(-i)$-fold composition of $\theta^{-1}$.

See [Shift representation of a one-sided sequence of real random variables](shift-representation-of-a-one-sided-sequence.md), [Stationary sequences of real random variables](stationary-sequences.md) and [Stationary ergodic sequences and their shifts](stationary-ergodic-sequences-and-their-shifts.md).

## Sources

- László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141, [open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1 and proof Step 2 (numbered pp. 1 and 3).
