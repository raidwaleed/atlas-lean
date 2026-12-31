# Number of visits of a path to a set

Let $(\mathcal X,\mathcal B)$ be a measurable space with countably generated $\mathcal B$, let $A\in\mathcal B$, and let $x=(x_n)_{n\ge0}$ be a sequence in $\mathcal X$. The number of visits of the path $x$ to $A$ is the number of elements

$$
\eta_A(x)=\#\{n\ge1:x_n\in A\}\in\{0,1,2,\dots\}\cup\{\infty\}.
$$

See [Return time of a path to a set](return-time-to-a-set.md) for the first of these times, and [Harris recurrence on a general state space](harris-recurrence-general-state-space.md) for a definition that asks for infinitely many visits.

## Remarks

Equivalently, $\eta_A(x)=\sum_{n=1}^\infty\mathbf 1_A(x_n)$. This formula is not part of the definition.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 9 (§9.1), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
