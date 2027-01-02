
# Linear saving in effective wealth

Take a steady state of the [task-based economy with dissipation shocks](task-based-economy-with-dissipation-shocks.md), with return $r > 0$, wages $w_z > 0$, discount rate $\rho > 0$ and inverse elasticity of intertemporal substitution $\sigma > 0$. Let $r > \rho$ and suppose that $g = (r - \rho)/\sigma < r$. For a household of skill type $z$, consider the plan with assets and consumption

$$a_{z,t} = \frac{w_z}{r}\,(e^{g t} - 1), \qquad c_{z,t} = (r - g)\, x_{z,t}, \qquad x_{z,t} = a_{z,t} + \frac{w_z}{r},$$

where $t \ge 0$ is the time since the last dissipation shock and $x_{z,t}$ is effective wealth. Then:

1. effective wealth is $x_{z,t} = (w_z/r)\, e^{g t}$ for $t \ge 0$, so $x_{z,0} = w_z/r$, and $\dot x_{z,t} = g\, x_{z,t}$ for $t > 0$;
2. the budget constraint $\dot a_{z,t} = w_z + r a_{z,t} - c_{z,t}$ holds for $t > 0$;
3. the natural debt limit $a_{z,t} \ge -w_z/r$ holds for $t \ge 0$;
4. consumption is positive for $t \ge 0$ and satisfies the Euler equation $\dot c_{z,t}/c_{z,t} = (r - \rho)/\sigma$ for $t > 0$;
5. the transversality condition $e^{-\rho t} c_{z,t}^{-\sigma} x_{z,t} \to 0$ as $t \to \infty$ holds.

## Remarks

For fixed $w_z, r, \sigma > 0$ the same calculation applies without assuming a steady state, since the steady state enters only through $w_z > 0$, $r > 0$ and $\sigma > 0$. In the task-based economy with dissipation shocks, let $r > \rho$ and suppose $g = (r - \rho)/\sigma < r$. Then the plan

$$c_{z,t} = (r - g)\, x_{z,t}, \qquad \dot x_{z,t} = g\, x_{z,t}, \qquad x_{z,0} = w_z/r,$$

that is, $a_{z,t} = (w_z/r)(e^{g t} - 1)$, satisfies the budget constraint, the natural debt limit, the Euler equation $\dot c/c = (r - \rho)/\sigma$, and the transversality condition $e^{-\rho t} c_t^{-\sigma} x_t \to 0$.

For $w_z = 0$ the plan is $a = c = x = 0$: it satisfies the budget constraint and the debt limit, while $\dot c/c$ and $c^{-\sigma} x$ are not defined.

## Proof sketch

(outline; not compared with the source's proof)

The proof is a direct computation; it cites no outside theorem.

Since $\dot x = \dot a$ and $w_z + r a = r x$, the budget constraint reads $\dot x = r x - c$. With $c = (r - g) x$ this is $\dot x = g x$, so $x_t = (w_z/r) e^{g t} > 0$, which is the debt limit $a \ge -w_z/r$. Consumption is proportional to $x$, so $\dot c/c = g = (r - \rho)/\sigma$. Finally, $e^{-\rho t} c_t^{-\sigma} x_t$ is a constant times $e^{(-\rho - \sigma g + g) t} = e^{-(r - g) t}$, which tends to $0$ because $g < r$.

## Sources
- B. Moll, L. Rachel and P. Restrepo, "Uneven growth: automation's impact on income and wealth inequality", *Econometrica* 90(6):2645–2683, 2022, <https://doi.org/10.3982/ECTA19417> (version read: the published article in UCL Discovery, <https://discovery.ucl.ac.uk/id/eprint/10160452/>): Section 2.1, Lemma 1 and the policy functions (3). The source states that these policies solve the household problem; this page states the conditions they satisfy, and their optimality is a planned statement of this card.
