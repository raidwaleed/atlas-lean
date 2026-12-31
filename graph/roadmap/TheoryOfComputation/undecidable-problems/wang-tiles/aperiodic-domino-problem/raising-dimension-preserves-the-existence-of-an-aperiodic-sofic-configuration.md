# Raising dimension preserves the existence of an aperiodic sofic configuration

Let $d>3$ be an integer. A [sofic subshift](subshifts-and-the-aperiodic-domino-problem.md)
$Y\subseteq\Sigma^{\mathbb Z^3}$ is given by finite alphabets $A,\Sigma$, a finite
list of forbidden patterns defining a shift of finite type $X\subseteq A^{\mathbb Z^3}$,
and a map $\pi:A\to\Sigma$ applied at every site, so that
$Y=\{\pi\circ x:x\in X\}$.

A [period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
of a configuration $y$ is a vector $p$ with $y(i+p)=y(i)$ at every site $i$.
A configuration is aperiodic if its only period is zero. Suppose every period
$p=(p_1,p_2,p_3)$ of every $y\in Y$ satisfies $p_1=0$. This condition concerns the
visible configurations $\pi\circ x$, not their preimages in $X$.

There is an algorithm that, given $d$ and this presentation, computes a finite-type
cover on $\mathbb Z^d$ and a letter-to-letter map onto a sofic subshift $Y'$ over
a finite alphabet such that

$$
Y'\text{ contains an aperiodic configuration}
\quad\Longleftrightarrow\quad
Y\text{ contains an aperiodic configuration}.
$$

The algorithm need not decide the condition on periods. The equivalence includes
the case $Y=\varnothing$.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)

## Proof depends on

- [Nonempty strongly aperiodic shifts of finite type in every dimension at least two](a-nonempty-finite-type-shift-with-no-period-in-any-dimension-at-least-two.md)

## Sources

- The result is derived here.
