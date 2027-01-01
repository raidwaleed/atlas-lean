# Uniqueness in law of a finite continuous-time Markov chain

Let $Q$ be a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a finite set $S$ with the discrete σ-algebra, let $P(t)=e^{tQ}$ be its [transition function](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md), and let $\pi$ be a probability vector on $S$. Let $X=(X_t)_{t\ge0}$ be a process with values in $S$, on any probability space, such that for every integer $n\ge0$, all times $0=t_0\lt t_1\lt\cdots\lt t_n$ and all $i_0,\ldots,i_n\in S$

$$
\mathbb P(X_{t_k}=i_k\text{ for }0\le k\le n)=\pi(i_0)\prod_{k=1}^n P(t_k-t_{k-1})(i_{k-1},i_k).
$$

Then the law of $X$ on the functions $[0,\infty)\to S$, with the product σ-algebra, is the [path law](../stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md) of the chain with rate matrix $Q$ and initial law $\pi$. In particular, two such processes with the same $Q$ and $\pi$ have the same law.

The statement is derived here, for the uniqueness of the path law in the source below.

## Proof sketch

Write $\mathbb P_\pi$ for the path law. By [the formula for a fixed start](ctmc-input-measure-real-ctmc-path-fdd.md), averaged over the start with the weights $\pi(i)$, the coordinate process under $\mathbb P_\pi$ satisfies the displayed formula too. Let $J\subset[0,\infty)$ be finite and write $J\cup\{0\}=\{t_0\lt\cdots\lt t_n\}$. The formula gives the joint law of the process at the times $t_0,\ldots,t_n$, and by summation the joint law at the times in $J$. So the law of $X$ and $\mathbb P_\pi$ have the same image under restriction to each finite $J$, and [they are equal](../../../foundations/kolmogorov-extension-theorem/is-projective-limit-unique.md).

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md): the assumption on $Q$.
- [Transition semigroup of a continuous-time Markov chain](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md): the matrices $P(t)$.
- [Path law of a finite continuous-time Markov chain with a random start](../stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md): the law in the conclusion.

## Proof depends on

- [Finite-dimensional distributions](ctmc-input-measure-real-ctmc-path-fdd.md): the path law satisfies the displayed formula.
- [Uniqueness of a projective limit of finite measures](../../../foundations/kolmogorov-extension-theorem/is-projective-limit-unique.md): the laws at finitely many times determine the law on the product.

## Expansion

- Compare this statement with the uniqueness statement on p. 31 of the source below.

## Sources

- J. M. Swart, [*A Course in Interacting Particle Systems*](https://arxiv.org/abs/1703.10007v1), lecture notes, arXiv:1703.10007v1 (2017), §2.2, (2.3)–(2.5) and the uniqueness statement on p. 31 (path law).
