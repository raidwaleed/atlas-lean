# At the single-pattern load, a Hamming sphere is almost never almost entirely directly attracted

Let $n \ge 2$ and $m \ge 1$, and let $x^{(1)}, \dots, x^{(m)} \in \{-1, 1\}^n$ be random patterns whose $mn$ coordinates are independent, each equal to $1$ or $-1$ with probability $1/2$. Let $T$ be the outer-product matrix with $T_{ij} = \sum_{\mu=1}^m x^{(\mu)}_i x^{(\mu)}_j$ for $i \ne j$ and $T_{ii} = 0$, as for the [binary Hopfield network](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md). A probe $y \in \{-1, 1\}^n$ is *directly attracted* to $x^{(\mu)}$ if $x^{(\mu)}_i (T y)_i > 0$ for every $i$. Logarithms are natural.

Fix $0 < \rho < 1/2$ and $t > 0$, and consider sizes $n$ with $\rho n$ an integer and

$$
m(n) = (1 - 2\rho)^2 \frac{n}{2 \ln n} \Big[ 1 + \frac{\frac12 \ln \ln n + \ln(t \sqrt{4\pi})}{\ln n} + o\Big(\frac{1}{\ln n}\Big) \Big].
$$

For a pattern $x^{(\mu)}$ let $F_\mu$ be the fraction of the vectors at Hamming distance exactly $\rho n$ from $x^{(\mu)}$ that are directly attracted to $x^{(\mu)}$. Then for every sequence $\epsilon_n \to 0$ of deterministic numbers in $[0, 1]$,

$$
P\big(F_1 \ge 1 - \epsilon_n\big) \to 0 ,
$$

so the expected number of patterns $\mu$ with $F_\mu \ge 1 - \epsilon_n$ is $o(m(n))$. The same holds when the fraction is taken over the Hamming ball of radius $\rho n$ instead of its outer sphere.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Proof depends on

- [Row sums of the outer-product Hopfield matrix as sums of independent signs](hopfield-outer-product-row-sums-as-sign-sums.md), for the fields after gauging the first pattern
- [Normal approximation for binomial counts in the moderate-deviation range](binomial-normal-approximation-in-the-moderate-deviation-range.md), its local form and its form for sums of signs

## Expansion

- Source check: compare with Section V and Section IX of the source cited below, in particular with the event that its proof controls.

## Sources

- R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, <https://doi.org/10.1109/TIT.1987.1057328> (not read; unverified), as background for the model. The statement in this form and its proof are derived here.
