# One-dimensional run-and-tumble (telegrapher) process

Fix the [data of a one-dimensional run-and-tumble motion](run-and-tumble-motion-data.md) on a probability space: a speed $v>0$, a reversal rate $\gamma>0$, an initial position $x_0\in\mathbb R$, a random initial orientation with values in $\{-1,+1\}$ and a Poisson process of rate $\gamma$ independent of it. Let $\sigma_t\in\{-1,+1\}$ be the [orientation](run-and-tumble-orientation.md) at time $t\ge0$. The one-dimensional run-and-tumble process, also called the Kac–Goldstein telegrapher process, is the family $(X_t)_{t\ge0}$ given at each sample point by

$$
X_t=\begin{cases}\displaystyle x_0+v\int_0^t\sigma_s\,ds&\text{if }s\mapsto\sigma_s\text{ is Lebesgue integrable on }[0,t],\\x_0&\text{otherwise.}\end{cases}
$$

See [Orientation autocorrelation of the run-and-tumble process](run-and-tumble-orientation-autocorrelation.md) for the second moments of the orientation, and [Mean-square displacement of the run-and-tumble process](run-and-tumble-mean-square-displacement.md) for the second moment of the displacement $X_t-x_0$.

## Remarks

Almost surely the path of the Poisson process is nondecreasing, the first case holds for every $t\ge0$, and $t\mapsto X_t$ is continuous and piecewise linear, with slope $v$ or $-v$. The second case is a convention. At every sample point $|X_t-x_0|\le vt$ for all $t\ge0$, since $|\sigma_s|=1$. This is not part of the definition.

When the paths of the Poisson process are right-continuous, the pair $(X_t,\sigma_t)_{t\ge0}$ is a piecewise-deterministic Markov process on $\mathbb R\times\{-1,+1\}$, whereas the position $X_t$ alone is non-Markovian. This is not part of the definition.

For any initial orientation $\sigma_0 \in \{-1, +1\}$, the orientation autocorrelation is $\mathbb{E}[\sigma_s \sigma_t] = e^{-2\gamma |t - s|}$ ($s, t \ge 0$), giving mean-square displacement

$$
\mathbb{E}\bigl[(X_t - x_0)^2\bigr] = \frac{v^2}{2\gamma^2}\bigl(2\gamma t - 1 + e^{-2\gamma t}\bigr) \qquad (t \ge 0).
$$

## Sources

- S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*, Quart. J. Mech. Appl. Math. 4(2) (1951), 129–156, [Oxford Academic](https://doi.org/10.1093/qjmam/4.2.129).
- M. Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math. 4(3) (1974), 497–509, [Project Euclid](https://doi.org/10.1216/RMJ-1974-4-3-497).
- K. Malakar, V. Jemseena, A. Kundu, K. Vijay Kumar, S. Sabhapandit, S. N. Majumdar, S. Redner, and A. Dhar, *Steady state, relaxation and first-passage properties of a run-and-tumble particle in one-dimension*, J. Stat. Mech. (2018), 043215, Section 2, [IOP](https://doi.org/10.1088/1742-5468/aab84f).
