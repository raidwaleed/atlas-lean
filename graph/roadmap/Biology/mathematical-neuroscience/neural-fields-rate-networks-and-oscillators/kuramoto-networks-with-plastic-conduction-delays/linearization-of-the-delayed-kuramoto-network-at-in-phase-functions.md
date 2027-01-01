# Linearization of the delayed Kuramoto network at in-phase functions

Take the [delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md) of $N \ge 2$ oscillators with natural frequency $\omega_0$, gain $g > 0$, coefficients $a_{ij} \in \{0,1\}$ with $a_{ii} = 0$, and delays $\tau^0_{ij} \ge 0$. Let $\bar\tau$ be the largest of the numbers $\tau^0_{ij}$, and let $C$ be the space of the continuous functions $\psi = (\psi_1, \dots, \psi_N) \colon [-\bar\tau, 0] \to \mathbb{R}^N$ with the supremum norm. For $\psi \in C$ put

$$
F_i(\psi) = \omega_0 + \frac{g}{N}\sum_{j=1}^N a_{ij}\,\sin\bigl(\psi_j(-\tau^0_{ij}) - \psi_i(0)\bigr), \qquad 1 \le i \le N,
$$

so that the system of the network is $\frac{d\theta_i}{dt}(t) = F_i(\theta_t)$ with $\theta_t(s) = \theta(t+s)$ for $s \in [-\bar\tau, 0]$.

Let $\Omega, b \in \mathbb{R}$, and let $\theta_i(t) = \Omega t + b$ for every $i$ and every $t \in \mathbb{R}$. Then $F = (F_1, \dots, F_N) \colon C \to \mathbb{R}^N$ is Fréchet differentiable at $\theta_t$ for every $t \in \mathbb{R}$, and its derivative there is the continuous linear map $\psi \mapsto (L_1(\psi), \dots, L_N(\psi))$ with

$$
L_i(\psi) = \frac{g}{N}\sum_{j=1}^N a_{ij}\cos(\Omega\tau^0_{ij})\bigl(\psi_j(-\tau^0_{ij}) - \psi_i(0)\bigr) .
$$

The linear delay system with this derivative as its right-hand side is

$$
\frac{d\epsilon_i}{dt}(t) = \frac{g}{N}\sum_{j=1}^N a_{ij}\cos(\Omega\tau^0_{ij})\bigl(\epsilon_j(t-\tau^0_{ij}) - \epsilon_i(t)\bigr), \qquad t \ge 0, \quad 1 \le i \le N.
$$

If $\theta$ is an in-phase solution of the network, this is the linear system for the perturbations $\epsilon_i$ in $\theta_i(t) = \Omega t + b + \epsilon_i(t)$. Otherwise the first-order equation for $\epsilon$ has the additional constant term $F(\theta_t) - (\Omega, \dots, \Omega)$. This delay system is not part of the formal statement, which gives the derivative.

## Remarks

See [Characteristic roots of the linearized delayed Kuramoto network](characteristic-roots-of-the-linearized-delayed-kuramoto-network.md).

## Proof sketch

The difference $\psi_j(-\tau^0_{ij}) - \psi_i(0)$ is a continuous linear function of $\psi$, and its value at $\theta_t$ is $-\Omega\tau^0_{ij}$. The derivative of the sine there is $\cos(\Omega\tau^0_{ij})$.

## Sources

- S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10 (2020) 16, <https://doi.org/10.1186/s13408-020-00091-y>, PMCID PMC7494726. Section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) (the non-plastic case $\kappa = 0$).
