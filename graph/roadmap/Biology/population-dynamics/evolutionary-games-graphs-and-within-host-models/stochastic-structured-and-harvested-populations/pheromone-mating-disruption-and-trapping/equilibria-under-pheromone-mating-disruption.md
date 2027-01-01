# Equilibria under pheromone mating disruption

This page covers a mating-structured insect pest population in which pheromone lures disrupt mating and trap the males they attract. It asks which equilibria the population has, and how their number and position change with the lure strength $Y_P$.

**Model.** In the mating-structured pest model (immatures $I$, unmated females $Y$, mated females $F$, males $M$), add pheromone lures equivalent to $Y_P > 0$ virtual females. A male is attracted to wild females with probability $Y/(Y+Y_P)$ and to lures with probability $Y_P/(Y+Y_P)$. Lured males are killed or captured at rate $\alpha \ge 0$:

$$ \dot I = b\Big(1-\frac IK\Big)F - (\nu_I+\mu_I)I, \quad \dot Y = r\nu_I I - \nu_Y \min\Big\{\frac{\gamma M}{Y+Y_P},1\Big\} Y + \delta F - \mu_Y Y, \quad \dot F = \nu_Y \min\Big\{\frac{\gamma M}{Y+Y_P},1\Big\} Y - (\delta+\mu_F)F, \quad \dot M = (1-r)\nu_I I - \Big(\mu_M + \alpha\frac{Y_P}{Y+Y_P}\Big)M. $$

The parameters are:
- $b$: the egg-laying rate;
- $K$: the carrying capacity;
- $r$: the female proportion at emergence;
- $\nu_I$, $\nu_Y$: the transfer rates $I\to Y,M$ and $Y\to F$;
- $\delta$: the return rate $F\to Y$;
- $\mu_I,\mu_Y,\mu_F,\mu_M$: the death rates;
- $\gamma$: the number of females one male can fertilise.

The trivial equilibrium is $TE=(0,0,0,0)$.

Assume the uncontrolled population is established in the male-abundance regime: $\mathcal N_0 > 1$ and $Y^* < \gamma M^*$. Here $\mathcal N_0 = \frac{b r\nu_I\nu_Y}{(\mu_I+\nu_I)((\nu_Y+\mu_Y)(\delta+\mu_F)-\delta\nu_Y)}$ is the basic offspring number of the uncontrolled model ($Y_P=0$, $\alpha=0$). $EE^* = (I^*,Y^*,F^*,M^*)$ is its positive equilibrium, with $I^*=(1-1/\mathcal N_0)K$, $Y^* = \frac{r\nu_I(\delta+\mu_F)}{(\nu_Y+\mu_Y)(\delta+\mu_F)-\delta\nu_Y}I^*$ and $M^* = \frac{(1-r)\nu_I}{\mu_M}I^*$. Set

$$ Y_P^* = \frac{\gamma M^* - Y^*}{1 + \alpha/\mu_M}. $$

In the male-scarcity region $\gamma M < Y+Y_P$, the $I$-coordinates of the positive equilibria are among the roots in $[0,\min\{I_1,I_2\}]$ of $\psi(I) = \eta(Y_P,I)$. Here:
- $\psi(I) = I\xi(I)\phi(I)$;
- $\xi(I) = \nu_Y\gamma(1-r)\nu_I b(1-I/K) - (\delta+\mu_F)(\nu_I+\mu_I)\mu_M$;
- $\phi(I) = r\nu_I b(1-I/K) - \mu_F(\nu_I+\mu_I)$;
- $\eta(Y_P,I) = \mu_Y(\delta+\mu_F)(\nu_I+\mu_I)(\mu_M+\alpha)b(1-I/K)Y_P$;
- $I_1$ and $I_2$ are the roots of $\xi$ and $\phi$.

So $\eta(Y_P,\cdot)$ is a line through $(K,0)$ with slope proportional to $Y_P$. $Y_P^{**}$ is the value of $Y_P$ at which this line is tangent to the graph of the cubic $\psi$ on $[0,\min\{I_1,I_2\}]$. For $0<Y_P<Y_P^{**}$ there are two roots $I^{(1)}_{MD} < I^{(2)}_{MD}$. The roots are candidates; retain only those satisfying the region inequality. $EE^{(1)}_{MD}$ and $EE^{(2)}_{MD}$ are the corresponding candidates: $F=\frac{(\nu_I+\mu_I)I}{b(1-I/K)}$, $Y=\frac{r\nu_I I-\mu_F F}{\mu_Y}$, $M=\frac{(1-r)\nu_I I}{\mu_M+\alpha Y_P/(Y+Y_P)}$.

**Theorem.** For every $Y_P > 0$ the trivial equilibrium $TE$ is asymptotically stable (the control creates a strong Allee effect). This page also assumes that the tangency which defines $Y_P^{**}$ lies strictly below $I^*$. Then $Y_P^{**} > Y_P^*$, and:

1. if $0 < Y_P < Y_P^*$, there are two positive equilibria: a lower one $EE^{(1)}_{MD}$ and $EE^\# = (I^*,Y^*,F^*,M^\#)$. $EE^\#$ is asymptotically stable. Only $M$ can decrease, and decreases strictly if $\alpha>0$: $M^\# = M^*/\big(1 + \alpha Y_P/(\mu_M(Y^*+Y_P))\big)$;
2. if $Y_P^* < Y_P < Y_P^{**}$, there are two positive equilibria $EE^{(1)}_{MD}$ and $EE^{(2)}_{MD}$, both in the male-scarcity region;
3. if $Y_P > Y_P^{**}$, there is no positive equilibrium.

## Expansion

Below $Y_P^*$ the lures do not push the established equilibrium out of male abundance. Mating is unaffected, and only $M$ can decrease, strictly if $\alpha>0$. Between the thresholds both positive equilibria lie in the male-scarcity region. Existence of positive equilibria does not imply persistence from every initial state. With the parameter set used in the paper, raising the capture rate from $\alpha = 0$ to $\alpha = 0.1$ cuts both $Y_P^*$ and $Y_P^{**}$ by about $90\%$. This is why mating disruption works much better combined with trapping.

## Depends on

- [Basic offspring number of a mating-structured insect pest model](basic-offspring-number-of-a-mating-structured-insect-pest-model.md)

## Proof depends on

None.

## Sources

- Roumen Anguelov, Claire Dufourd, Yves Dumont, "Mathematical model for pest-insect control using mating disruption and trapping", arXiv:1608.04880 (2016): Section 3.3.2, Theorem 6 (with $EE^\#$ and $Y_P^*$ from Theorem 4 and $Y_P^{**}$ from Theorem 5). <https://doi.org/10.48550/arXiv.1608.04880> Published version: Applied Mathematical Modelling 52 (2017), 437-457, <https://doi.org/10.1016/j.apm.2017.07.060>.
