# Predator–prey model with generalized Holling response, mutual interference and a refuge

Let $a_1, b_1, a_2, w_0, w_1, d$ be positive constants, let $0 < m_1 \le 1$ and $0 < m_2 \le 1$, and let $r \in [0,1]$. The model is the system

$$\dot x_1 = a_1 x_1 - b_1 x_1^2 - w_0 \Bigl(\frac{r x_1}{r x_1 + d}\Bigr)^{m_1} x_2^{m_2}, \qquad \dot x_2 = -a_2 x_2 + w_1 \Bigl(\frac{r x_1}{r x_1 + d}\Bigr)^{m_1} x_2^{m_2}$$

for a prey density $x_1$ and a predator density $x_2$. The constants are the prey growth rate $a_1$ and self-limitation rate $b_1$, the predator death rate $a_2$, the predation rate $w_0$, the conversion rate $w_1$, the constant $d$ in the response term, the feeding exponent $m_1$ and the mutual-interference exponent $m_2$. The number $r$ is the fraction of prey exposed to predators. The model with $r = 1$ is called the model without refuge.

For a real number $T$, a pair of functions $x_1, x_2 : \mathbb{R} \to \mathbb{R}$ is called a *positive solution on $[0, T)$* when, at every $t \in [0, T)$, both $x_1(t)$ and $x_2(t)$ are positive and $x_1$ and $x_2$ have the derivatives given by the system. The derivatives are two-sided, also at $t = 0$.

This definition makes sense for all real values of the constants, of $r$ and of $T$; $r \in [0,1]$ is the range in which $r$ is a fraction. For this, a quotient with denominator $0$ is read as $0$, and a power $u^m$ is read as $|u|^m \cos(\pi m)$ for $u < 0$, as $0$ for $u = 0$ and $m \ne 0$, and as $1$ for $u = m = 0$.

## Sources

- K. Antwi-Fordjour, R. D. Parshad, M. A. Beauregard, "Dynamics of a predator-prey model with generalized Holling type functional response and mutual interference" (2020), Section 2 (model) and Section 5 (model with a refuge), <https://doi.org/10.48550/arXiv.2003.02712>.
