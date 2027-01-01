# Bias of the Good–Turing estimate on a finite set of species

Let $A$ be a finite set of species with probabilities $p_a \ge 0$, $\sum_{a \in A} p_a = 1$. Draw an i.i.d. sample of size $N \ge 1$ from $(p_a)$. Let $n_1(N)$ be the number of species that occur exactly once in the sample, and let $M_0(N)$ be the total probability of the species that do not occur in it. The Good–Turing estimate of $M_0(N)$ is $n_1(N)/N$. Its bias is

$$
E\Bigl[\frac{n_1(N)}{N}\Bigr] - E[M_0(N)] = \sum_{a \in A} p_a^2 (1 - p_a)^{N-1} \ge 0 ,
$$

where $0^0 = 1$.

See [Bias of the Good–Turing estimate of the missing mass](good-turing-missing-mass-bias.md) and [The Good–Turing identity for the missing mass](good-turing/expect-missing-mass.md).

## Sources

- D. McAllester and R. E. Schapire, *On the Convergence Rate of Good-Turing Estimators*, COLT 2000, Theorem 1 with $k=0$ and its proof (not read; unverified). The [journal submission draft of 17 May 2001](https://www.schapire.net/papers/good-turing.pdf) has it in §2, pp. 3–4, as Theorem 1 at $k=0$ (not read; unverified).
