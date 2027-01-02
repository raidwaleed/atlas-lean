# A valid big-M bound for an indicator inequality

Let $n$ be a natural number, $X\subseteq\mathbb R^n$, $a\in\mathbb R^n$ and $b, M\in\mathbb R$, and suppose $a^{\mathsf T}y-b\le M$ for every $y\in X$. For $x\in X$ and a real number $z\in\{0,1\}$, the implication $z=1\implies a^{\mathsf T}x\le b$ is equivalent to the single row $a^{\mathsf T}x\le b+M(1-z)$.

## Proof sketch

At $z=1$ the row is the required inequality. At $z=0$ the implication holds vacuously, and the row $a^{\mathsf T}x\le b+M$ holds throughout $X$ by the bound on $M$.

## Remarks

A constant $M$ smaller than $a^{\mathsf T}x-b$ at some $x\in X$ would exclude that point with $z=0$. The row enforces an implication, not its converse: $z=0$ is allowed even when $a^{\mathsf T}x\le b$.

## Sources

- MOSEK, [*Modeling Cookbook*, version 3.4.0, chapter 9](https://docs.mosek.com/modeling-cookbook/mio.html), §9.1.3, indicator constraints (not read; unverified).
