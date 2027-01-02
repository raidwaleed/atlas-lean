# Symmetric equilibria and characteristic factorization of the two-delay neocortex model

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$. The system is equivariant under the swap $\xi(x_1, x_2) = (x_2, x_1)$. For real $k_1, k_2$ put

$$\Delta_\pm(\lambda) = \lambda + 1 + k_1 e^{-\lambda\tau_1} \pm k_2 e^{-\lambda\tau_2}.$$

**Theorem.**

1. *(Equilibria.)* The origin is an equilibrium, and every equilibrium $(x_1^*, x_2^*)$ is symmetric: $x_1^* = x_2^*$.
2. *(Factorization.)* At a symmetric equilibrium $(x^*, x^*)$ put $k_1 = \alpha_1\beta_1 S'(\beta_1 x^*)$ and $k_2 = \alpha_2\beta_2 S'(\beta_2 x^*)$. Then $k_1, k_2 > 0$, the linearization is

    $$\dot u(t) = -u(t) - k_1 u(t - \tau_1) + k_2\, \xi u(t - \tau_2),$$

    and its characteristic function is the determinant of

    $$\Delta(\lambda) = \begin{pmatrix} a & -b \\ -b & a\end{pmatrix}, \qquad a = \lambda + 1 + k_1 e^{-\lambda\tau_1}, \quad b = k_2 e^{-\lambda\tau_2},$$

    that is, $\det\Delta(\lambda) = \Delta_+(\lambda)\,\Delta_-(\lambda)$. For $\lambda \in \mathbb C$ and $v \in \mathbb C^2$ with $v \ne 0$, the function $e^{\lambda t}v$ solves the linearization if and only if $\Delta_-(\lambda) = 0$ and $\xi v = v$ (in-phase mode), or $\Delta_+(\lambda) = 0$ and $\xi v = -v$ (anti-phase mode).
3. *(Zero eigenvalue.)* For the same $k_1, k_2$, a constant $v \ne 0$ solves the linearization if and only if $1 + k_1 - k_2 = 0$ and $\xi v = v$. So a zero eigenvalue occurs exactly for $k_2 = 1 + k_1$, and its eigenvectors are in-phase.
4. *(Imaginary roots.)* Let $k_1, k_2$ be real, $\omega \ne 0$ real and $\sigma \in \{1, -1\}$, and let $\Delta_\sigma$ be $\Delta_+$ for $\sigma = 1$ and $\Delta_-$ for $\sigma = -1$. If $\sin(\omega(\tau_2 - \tau_1)) \ne 0$, then $\Delta_\sigma(i\omega) = 0$ if and only if

    $$k_1 = -\frac{\sin\omega\tau_2 + \omega\cos\omega\tau_2}{\sin(\omega(\tau_2 - \tau_1))}, \qquad k_2 = \sigma\,\frac{\sin\omega\tau_1 + \omega\cos\omega\tau_1}{\sin(\omega(\tau_2 - \tau_1))}.$$

    If $\sin(\omega(\tau_2 - \tau_1)) = 0$, then $\Delta_\sigma(i\omega) = 0$ if and only if $\cos\omega\tau_1 \ne 0$, $\omega = -\tan\omega\tau_1 = -\tan\omega\tau_2$ and

    $$k_1 + \sigma\cos(\omega(\tau_2 - \tau_1))\, k_2 = -\frac{1}{\cos\omega\tau_1},$$

    where $\cos(\omega(\tau_2 - \tau_1)) = \pm 1$.

The linearization has a zero eigenvalue if and only if $1 + k_1 + k_2 = 0$ or $1 + k_1 - k_2 = 0$. Since $k_1, k_2 > 0$, only the second (in-phase) condition can hold, so there are no symmetry-breaking steady-state bifurcations; by part 1 every equilibrium is symmetric in any case.

For frequencies with $\sin(\omega(\tau_2-\tau_1)) \ne 0$, the two displayed values of $(k_1, k_2)$ in part 4, as functions of $\omega$, are the curves $h_+$ (for $\sigma = 1$) and $h_-$ (for $\sigma = -1$) on which Hopf bifurcations are sought. For the periodic solutions at Hopf bifurcations, and the conditions under which they are in-phase or anti-phase, see [Periodic solutions at Hopf bifurcations of the two-delay neocortex model](periodic-solutions-at-hopf-bifurcations-of-the-two-delay-neocortex-model.md).

## Proof sketch

An equilibrium satisfies $x_i^* + \alpha_1 S(\beta_1 x_i^*) = \alpha_2 S(\beta_2 x_j^*)$ for $\{i, j\} = \{1, 2\}$. So the strictly increasing function $x + \alpha_1 S(\beta_1 x) + \alpha_2 S(\beta_2 x)$ takes the same value at $x_1^*$ and $x_2^*$, and they are equal. Another proof: $H(x) = \beta_2^{-1} S^{-1}\big(\alpha_2^{-1}(x + \alpha_1 S(\beta_1 x))\big)$ is strictly increasing where it is defined, equilibria satisfy $x_2^* = H(x_1^*)$ and $x_1^* = H(x_2^*)$, and $x_1^* < x_2^*$ would give $x_2^* = H(x_1^*) < H(x_2^*) = x_1^*$. The characteristic matrix $\Delta(\lambda)$ is circulant, so $(1, 1)$ and $(1, -1)$ are eigenvectors with eigenvalues $a - b$ and $a + b$, which differ because $b \ne 0$. Part 3 follows from $\Delta_+(0) = 1 + k_1 + k_2 > 0$. For part 4, the real and imaginary parts of $\Delta_\sigma(i\omega) = 0$ are two linear equations for $k_1$ and $\sigma k_2$ with determinant $\sin(\omega(\tau_2 - \tau_1))$; if it vanishes, the sines and cosines at $\omega\tau_1$ and $\omega\tau_2$ agree up to the common factor $\cos(\omega(\tau_2 - \tau_1))$.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2 (Theorems 1, 2, 5, 6 and 7). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171 (not read; unverified).
