# Binary switch model of threshold-dependent growth

The binary switch model gives the per-capita growth rate $\frac{1}{C}\frac{dC}{dt}$ at density $C \in (0, 1]$, for a threshold $M \in \{0, \dots, 5\}$, proliferation rates $r, R \ge 0$ and death fractions $\alpha, \beta \in [0, 1]$. An individual with at most $M$ occupied neighbours, out of six, proliferates at rate $r$ and dies at rate $r\alpha$; one with more than $M$ proliferates at rate $R$ and dies at rate $R\beta$. The density itself satisfies $\frac{dC}{dt} = C\,g(C)$ for every $C \in [0, 1]$, where $g(C)$ is the right-hand side of (4), a polynomial in $C$. At $C = 0$ the quotient $\frac{1}{C}\frac{dC}{dt}$ is undefined; $g$ extends it continuously, with $g(0) = r(1 - \alpha)$. For $C > 0$ the per-capita growth rate is

$$\frac{1}{C}\frac{dC}{dt} = r\sum_{j=0}^{M} \binom5j C^j (1-C)^{6-j}\Bigl[1 - \frac{6\alpha}{6-j}\Bigr] + \mathbf 1(M \le 4)\, R\sum_{j=M+1}^{5} \binom5j C^j (1-C)^{6-j}\Bigl[1 - \frac{6\beta}{6-j}\Bigr] - R\beta C^6, \tag{4}$$

where the indicator $\mathbf 1(M \le 4)$ is $1$ if $M \le 4$ and $0$ if $M = 5$.

**General mean-field law.** Individuals on a hexagonal lattice (six neighbours per site) proliferate into empty neighbouring sites and die at rates $p_n$ and $d_n$ that depend on the number $n \in \{0, \dots, 6\}$ of occupied neighbours. In the mean-field continuum limit the density $C(t) \in [0, 1]$ satisfies $\frac{dC}{dt} = C\,h(C)$, where $h(C)$ is the right-hand side of (1), again a polynomial in $C$, with $h(0) = p_0 - d_0$. For $C > 0$ the per-capita growth rate is

$$\frac{1}{C}\frac{dC}{dt} = (1 - C)\sum_{n=0}^{5} \gamma_n \binom5n C^n (1 - C)^{5-n} - \gamma_6 C^6, \qquad \gamma_n = \begin{cases} p_n - \dfrac{6 d_n}{6 - n}, & n = 0, \dots, 5, \\ d_6, & n = 6. \end{cases} \tag{1}$$

Set $p_n = r$, $d_n = r\alpha$ for $n \le M$ and $p_n = R$, $d_n = R\beta$ for $n > M$. Then (1) becomes (4), a five-parameter family $(r, R, \alpha, \beta, M)$ in place of the thirteen rates of (1).

**Logistic reduction.** If there is no switch, $r = R$ and $\alpha = \beta$, then for every $M$

$$\frac{dC}{dt} = rC(1 - \alpha - C).$$

For $r > 0$ and $\alpha < 1$ this is logistic growth with intrinsic rate $r(1-\alpha)$ and carrying capacity $1 - \alpha$, and its [explicit solution](../../../../logistic-and-delayed-growth/logistic-growth-equation/logistic.md) applies. For $\alpha = 1$ it is $dC/dt = -rC^2$, and for $r = 0$ it vanishes identically.

## Depends on

This node has no prerequisites.

## Proof depends on

None beyond the statement prerequisites; this page is a definition.

## Remarks

The source's claims beyond the statement above. Fadai and Simpson (2020), Section 2, the paragraph after Table 2: the source announces that the Binary Switch Model has at most three equilibria in (0, 1]. As printed, the source's statement omits the hypothesis that the right-hand side of (4) is not identically zero, without which it does not hold; the statement above does not make that claim. Conclusions: the Allee effects the source lists are (i) logistic growth, in the absence of a binary switch; (ii) the Weak Allee effect, a modification of the simpler model of logistic growth that leaves its equilibria and their stability as they are; (iii) an Extinction regime, in which every population density eventually dies out; (iv) the Strong Allee effect, in which a population under a critical density goes extinct instead of growing; and (v) the Hyper-Allee effect, with two distinct stable positive population densities.

On the continuum limit (Section 2, before equation (1)) (not read; unverified): the source works with this limit because the lattice model itself is hard to analyse. It stands for the average behaviour of a spatially uniform population, and the source reports good agreement between the two.

On the number of equilibria (Section 2, before Case 1) (not read; unverified): the per-capita growth rate is [a polynomial of degree at most six](../../../exists-polynomial-per-capita-rate.md), so there are at most six in (0, 1] unless it vanishes identically, and the source notes that they have no explicit formula in general.

On the parameters (end of Section 2, Case 3) (not read; unverified): the source finds the Weak Allee effect, the Extinction regime, the Strong Allee effect and the Hyper-Allee effect, the last with three distinct equilibria in (0, 1], when $M \in \{1, 2, 3, 4\}$ and $\beta \in [0, (5 - M)/6)$. Each of them occurs for suitable choices of the parameters in this range, not for every choice. The source counts at most three equilibria in (0, 1] there; as above, this needs the right-hand side of (4) not to be identically zero. For some choices there is no equilibrium in (0, 1].

## Sources

- N. T. Fadai and M. J. Simpson, *Population dynamics with threshold effects give rise to a diverse family of Allee effects*, Bull. Math. Biol. (2020), <https://doi.org/10.1007/s11538-020-00756-5>, PMCID PMC7292819 (Section 2, equations (1), (3) and (4), the paragraph after Table 2, and Cases 1–3; Conclusions). Also in Section 2: equations (2) and (5), the remark on logistic growth just before equation (4), and Table 2 (not read; unverified).
