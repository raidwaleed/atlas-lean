# Exponential tail of the return time to the origin under a linear Lyapunov function

Let $(Q(t))_{t\ge0}$ be the [Markov chain](constrained-homogeneous-random-walks.md) of a constrained homogeneous random walk in $\mathbb Z_+^d$, $d\ge1$, with a [linear Lyapunov function](linear-lyapunov-functions-for-constrained-walks.md) $w$ with nonnegative integer entries and a rational constant $\gamma>0$. Write $P_z$ for the law of the chain started at $z$, and put $\sigma=\inf\{t\ge0:Q(t)=0\}$ and $\tau=\inf\{t\ge1:Q(t)=0\}$, with the value $\infty$ if there is no such $t$. Put

$$
W=\sum_{i=1}^dw_i,\qquad \theta=\min\Bigl(\frac1W,\frac{\gamma}{2W^2}\Bigr),\qquad \beta=1-\frac{\theta\gamma}2 .
$$

Then $W\ge\gamma>0$, $\theta$ and $\beta$ are rational numbers computed from the walk, $w$ and $\gamma$, $0<\beta<1$, and for all $z\in\mathbb Z_+^d$ and integers $t\ge0$

$$
P_z(\sigma>t)\le e^{\theta w^{\mathsf T}z}\beta^t,\qquad P_0(\tau>t+1)\le 3\beta^t .
$$

## Depends on

- [Markov chain of a constrained walk](constrained-homogeneous-random-walks.md)
- [Linear Lyapunov functions for constrained random walks](linear-lyapunov-functions-for-constrained-walks.md)

## Proof depends on

- [Markov property, set-integral form](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-set-integral-shift.md), at time $1$

## Expansion

- Source check: compare with the exponential bounds that Section 8 of the source cited below takes from the mixing bounds of Meyn and Tweedie.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 8, in the numbering of arXiv:math/0204268v1 (not read; unverified), as background. The statement in this form and its proof are derived here.
