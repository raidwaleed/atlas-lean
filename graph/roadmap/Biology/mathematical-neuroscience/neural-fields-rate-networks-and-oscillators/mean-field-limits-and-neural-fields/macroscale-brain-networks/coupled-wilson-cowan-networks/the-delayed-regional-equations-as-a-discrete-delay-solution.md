# The delayed regional equations as a discrete-delay solution

Consider the Wilson–Cowan connectome with $N\ge 1$ regions, refractory constants $r_E=r_I=0$,
positive time constants $\tau_E,\tau_I$, nonnegative local weights $c_{EE},c_{EI},c_{IE},c_{II}$,
nonnegative coupling strength $\kappa$ and matrix entries $C_{kj}\ge 0$. Let $P_k,Q_k$ be real
constant inputs and $S_E,S_I:\mathbb R\to[0,1]$ smooth strictly increasing gains. Use a delay
$\tau_{kj}>0$ from $j$ to $k$ and put $r=\tau_{\max}=\max_{k,j}\tau_{kj}$.

Let $\varphi:[-r,0]\to\mathbb R^{2N}$ be continuous. For a continuous path $y=(E,I)$ on
$[-r,\infty)$ agreeing with $\varphi$ on $[-r,0]$, write $\psi_t(s)=y(t+s)$ for $t\ge 0$ and
$-r\le s\le 0$. Only the excitatory coupling between regions is delayed, through the drive
$D_k(\psi_t)=\kappa\sum_{j=1}^N C_{kj}E_j(t-\tau_{kj})$.

The following regional equations for $1\le k\le N$ and $t\ge 0$ use ordinary derivatives for
$t>0$ and right derivatives at zero:

$$
\begin{aligned}
\tau_E E'_k(t)&=-E_k(t)+S_E\bigl(c_{EE}E_k(t)-c_{EI}I_k(t)+D_k(\psi_t)+P_k\bigr),\\
\tau_I I'_k(t)&=-I_k(t)+S_I\bigl(c_{IE}E_k(t)-c_{II}I_k(t)+Q_k\bigr).
\end{aligned}
$$

They hold if and only if $y$ is a discrete-delay solution with history $\varphi$, history length
$r$, delays indexed by $(k,j)$ and the following field $f(t,x,w)$. For a current state $x$ and
an array of regional states $w=(w_{kj})$, use $x$ for the current activities in the two right
sides and use the excitatory coordinate of region $j$ in $w_{kj}$ for $E_j(t-\tau_{kj})$.
Divide the results by $\tau_E$ and $\tau_I$, respectively. The solution condition prescribes
the right derivative at every $t\ge 0$. Values of $y$ and $\varphi$ outside their stated domains
can be assigned arbitrarily. No left derivative at zero is required.

A constant path, including its history, satisfies the equations exactly when its value is an
equilibrium of the refractory-free model without delays.

## Depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md): the local terms and the undelayed equilibrium.
- [Delayed excitatory drive on a regional history](delayed-excitatory-drive-on-a-regional-history.md)
- [Solution of a delay differential equation with discrete delays](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/is-delay-solution.md)
- [A derivative vector at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [A derivative vector within a set](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md): the right derivative at $t$ uses $[t,\infty)$.

## Proof depends on

- [Derivative of a function into a product of normed spaces](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivative-of-a-function-into-a-product.md): the regional coordinates.
- [Right-derivative fencing on a closed interval](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/right-derivative-fencing.md): bounds on secant slopes at positive times.

## Remarks

The source's claims beyond the statement above.

- Simulations of a network of delay-coupled Wilson–Cowan regions with noise, just below the onset of oscillation, show
  resting-state functional clusters (Deco et al., 2009) (not read; unverified). For the same question Cabral et al. (2011) use
  regions that oscillate on their own, described by Kuramoto phase oscillators, and not this rate model (not read; unverified).

## Sources

The deterministic equations are defined here. The solution criterion and the characterization
of constant solutions are derived here. The references below concern the simulations in the remarks.

- G. Deco, V. Jirsa, A. R. McIntosh, O. Sporns, and R. Kötter, "Key role of coupling, delay, and noise in resting brain fluctuations," *Proceedings of the National Academy of Sciences* 106(25) (2009), 10302–10307. <https://doi.org/10.1073/pnas.0901831106> (not read; unverified).
- J. Cabral, E. Hugues, O. Sporns, and G. Deco, "Role of local network oscillations in resting-state functional connectivity," *NeuroImage* 57(1) (2011), 130–139. <https://doi.org/10.1016/j.neuroimage.2011.04.010> (not read; unverified)
