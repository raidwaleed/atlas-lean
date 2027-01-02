# Return time of a path to a set

Let $(\mathcal X,\mathcal B)$ be a measurable space with countably generated $\mathcal B$, let $A\in\mathcal B$, and let $x=(x_n)_{n\ge0}$ be a sequence in $\mathcal X$. The return time of the path $x$ to $A$ is

$$
\tau_A(x)=\begin{cases}\min\{n\ge1:x_n\in A\}&\text{if }x_n\in A\text{ for some }n\ge1,\\\infty&\text{otherwise.}\end{cases}
$$

See [Number of visits of a path to a set](number-of-visits-to-a-set.md) for the count of all such times.

## Remarks

Since only times $n\ge1$ enter, the value does not depend on $x_0$. This consequence is not part of the definition.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 9 (§9.1), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
