# Pheromone threshold for global pest eradication

This page asks how strong pheromone lures must be for mating disruption with trapping to eliminate a mating-structured insect pest population from every initial state. It also asks which small populations are eliminated at weaker lure strengths.

**Model.** In the mating-structured pest model (immatures $I$, unmated females $Y$, mated females $F$, males $M$), add pheromone lures equivalent to $Y_P > 0$ virtual females. A male is attracted to wild females with probability $Y/(Y+Y_P)$ and to lures with probability $Y_P/(Y+Y_P)$. Lured males are killed or captured at rate $\alpha \ge 0$:

$$ \dot I = b\Big(1-\frac IK\Big)F - (\nu_I+\mu_I)I, \quad \dot Y = r\nu_I I - \nu_Y \min\Big\{\frac{\gamma M}{Y+Y_P},1\Big\} Y + \delta F - \mu_Y Y, \quad \dot F = \nu_Y \min\Big\{\frac{\gamma M}{Y+Y_P},1\Big\} Y - (\delta+\mu_F)F, \quad \dot M = (1-r)\nu_I I - \Big(\mu_M + \alpha\frac{Y_P}{Y+Y_P}\Big)M. $$

The parameters are:
- $b$: the egg-laying rate;
- $K$: the carrying capacity;
- $r$: the female proportion at emergence;
- $\nu_I$, $\nu_Y$: the transfer rates;
- $\delta$: the return rate $F\to Y$;
- $\mu_\cdot$: the death rates;
- $\gamma$: the number of females one male can fertilise.

The trivial equilibrium is $TE=(0,0,0,0)$, and order on $\mathbb R^4_+$ is componentwise. Assume, as for the uncontrolled model ($Y_P=0$, $\alpha=0$), that $\mathcal N_0 = \frac{b r\nu_I\nu_Y}{(\mu_I+\nu_I)((\nu_Y+\mu_Y)(\delta+\mu_F)-\delta\nu_Y)} > 1$ and $Y^* < \gamma M^*$, where $(I^*,Y^*,F^*,M^*)$ is its positive equilibrium.

**Comparison system.** This system bounds the model above and is cooperative on $0 \le I \le K$:

$$ \dot I = b\Big(1-\frac IK\Big)F - (\nu_I+\mu_I)I, \quad \dot Y = r\nu_I I - \mu_Y Y + \delta F, \quad \dot F = \nu_Y\frac{\gamma M}{Y+Y_P}Y - (\delta+\mu_F)F, \quad \dot M = (1-r)\nu_I I - \Big(\mu_M + \alpha\frac{Y_P}{Y+Y_P}\Big)M. $$

Its positive equilibria have $I$ at the roots in $[0,I_1]$ of $\tilde\psi(I) = \eta(Y_P,I)$. Here:
- $\tilde\psi(I) = I\xi(I)\tilde\phi(I)$ is a fixed cubic;
- $\xi(I) = \nu_Y\gamma(1-r)\nu_I b(1-I/K) - (\delta+\mu_F)(\nu_I+\mu_I)\mu_M$;
- $\tilde\phi(I) = r\nu_I b(1-I/K) + \delta(\nu_I+\mu_I)$;
- $I_1$ is the root of $\xi$;
- $\eta(Y_P,I) = \mu_Y(\delta+\mu_F)(\nu_I+\mu_I)(\mu_M+\alpha)b(1-I/K)Y_P$ is a line through $(K,0)$ with slope proportional to $Y_P$.

$\tilde Y_P^{**}$ is the value of $Y_P$ at which this line is tangent to the graph of $\tilde\psi$ on $[0,I_1]$. Below it there are two such positive equilibria, and $\tilde E^{(1)}$ is the lower one. $Y_P^{**}$ is the same tangency value with $\tilde\phi$ replaced by $\phi(I) = r\nu_I b(1-I/K) - \mu_F(\nu_I+\mu_I)$, on $[0,\min\{I_1,I_2\}]$, where $I_2$ is the root of $\phi$. It is the threshold above which the model has no positive equilibrium.

**Theorem.** There is a computable threshold $\tilde Y_P^{**} \ge Y_P^{**}$, the value of $Y_P$ at which a line through $(K,0)$ with slope proportional to $Y_P$ becomes tangent to a fixed cubic, such that:

1. if $Y_P > \tilde Y_P^{**}$, $TE$ is globally asymptotically stable on $\mathbb R^4_+$, so any established or invading population is eliminated;
2. if $0 < Y_P \le \tilde Y_P^{**}$, the basin of attraction of $TE$ contains the order interval $\{x \in \mathbb R^4_+ : x < \tilde E^{(1)}\}$ below the lower equilibrium $\tilde E^{(1)}$ of the comparison system.

## Expansion

The full system is not monotone, because of the term $-\nu_Y\gamma M Y/(Y+Y_P)$ in $\dot Y$. The proof bounds it above by the comparison system, using cooperative comparison on $0 \le I \le K$ (above $K$, $\dot I \le -(\nu_I+\mu_I)I$ until $I$ enters that range): drop that term from $\dot Y$, and use $\gamma M/(Y+Y_P)$ in place of the minimum in $\dot F$. That system's positive equilibria are the intersections of the line $\eta(Y_P,\cdot)$ with the cubic $\tilde\psi(I)$ on $[0,I_1]$, and these disappear once $Y_P > \tilde Y_P^{**}$. Comparison and monotone convergence then force every solution of the original model to $0$.

## Depends on

- [Basic offspring number of a mating-structured insect pest model](basic-offspring-number-of-a-mating-structured-insect-pest-model.md)
- [Equilibria under pheromone mating disruption](equilibria-under-pheromone-mating-disruption.md)

## Proof depends on

None.

## Sources

- Roumen Anguelov, Claire Dufourd, Yves Dumont, "Mathematical model for pest-insect control using mating disruption and trapping", arXiv:1608.04880 (2016): Section 3.3.3, Theorem 8 (via the comparison system of Theorem 7). <https://doi.org/10.48550/arXiv.1608.04880> Published version: Applied Mathematical Modelling 52 (2017), 437-457, <https://doi.org/10.1016/j.apm.2017.07.060>.
