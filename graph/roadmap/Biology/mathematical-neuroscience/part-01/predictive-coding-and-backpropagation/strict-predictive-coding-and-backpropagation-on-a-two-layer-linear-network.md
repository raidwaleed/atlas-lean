# Strict predictive coding and backpropagation on a two-layer linear network

Consider the network of depth $L = 2$ on the real line with the maps $f_1(v; a) = av$ and $f_2(v; b) = bv$, at the parameters $a = 1$ and $b = 0$, for the input $x = 1$, the label $y = 1$ and the squared loss $\mathcal L = \frac12 (\hat y - y)^2$. Take strict predictive coding as in [Free energy of strict predictive coding](free-energy-of-strict-predictive-coding.md), with the belief $v_1 = 1$.

**Theorem.**

1. The belief $v_1$ equals the forward pass, $\hat v_1 = ax = 1$.
2. It is a fixed point of inference, $dv_1 = 0$.
3. The learning updates of strict predictive coding are $da = 0$ and $db = 1$.
4. The derivatives of the loss are $\partial \mathcal L/\partial a = 0$ and $\partial \mathcal L/\partial b = -1$.

So the updates $da$ and $db$ are the negative derivatives of the loss, and $(a, b)$ is not a critical point of the loss.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on strict predictive coding, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
