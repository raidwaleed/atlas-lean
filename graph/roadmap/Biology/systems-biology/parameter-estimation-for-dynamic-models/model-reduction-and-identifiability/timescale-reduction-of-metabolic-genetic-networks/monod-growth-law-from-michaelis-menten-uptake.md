# Monod growth law from Michaelis–Menten uptake

This page concerns the minimal metabolic–genetic network, in which one nutrient is taken up by an enzyme and one metabolite is converted into biomass. It asks what the network's long-timescale approximation becomes when nutrient uptake follows Michaelis–Menten kinetics.

**Setting.** The minimal network has one extracellular nutrient $Y$ (molar amount; concentration $y = Y/\vartheta_e$, where $\vartheta_e$ is the constant extracellular volume), one intracellular metabolite $X$ (concentration $x = X/\vartheta_c(t,P)$, where $\vartheta_c$ is the cellular volume) and one gene product $P$, which acts as the enzyme and is the biomass. It has an uptake reaction $Y \to X$ with rate $V_y = P f_y(y)$ and a biomass reaction $\alpha X \to P$ with rate $V_p = P f_p(x)$. Here $f_y$ and $f_p$ are kinetic terms, $\alpha$ is the metabolite cost of biomass and $\varepsilon \ll 1$ is the timescale ratio of biomass production to metabolism. Its *long-timescale approximation* is $\dot Y = -V_y$, $\dot P = \varepsilon V_p$ together with the quasi-steady-state constraint $V_y = \alpha\varepsilon V_p$, where a dot denotes $d/dt$ in the original time $t$. In the Michaelis–Menten law, $k_{\mathrm{cat}} > 0$ is the turnover number and $K_m > 0$ is the Michaelis constant. In the Monod model, $\mu(y)$ is the growth rate, $\mu_{\max}$ its maximum, $K_y$ the half-saturation constant and $\varrho$ the yield coefficient.

**Proposition.** In the minimal network $Y \to X$ (rate $V_y = P f_y(y)$) and $\alpha X \to P$ (rate $V_p = P f_p(x)$), if uptake is Michaelis–Menten, $V_y = k_{\mathrm{cat}}Py/(K_m + y)$, then the long-timescale approximation is the Monod growth model

$$\dot Y = -\frac{1}{\varrho}\mu(y)P, \qquad \dot P = \mu(y)P, \qquad \mu(y) = \frac{\mu_{\max}y}{K_y + y},$$

with substrate $Y$, biomass $P$, yield coefficient $\varrho = 1/\alpha > 0$, half-saturation $K_y = K_m$ and $\mu_{\max}$ proportional to $k_{\mathrm{cat}}/\alpha$.

Remark on the yield. The yield $\varrho = 1/\alpha$ is positive because $\alpha > 0$. The weaker bound $\varrho \ge 0$ is printed in the cited proposition, but its proof identifies $\varrho = 1/\alpha$, and $\varrho = 0$ would leave the substrate equation undefined.

The empirical Monod law thus follows from Michaelis–Menten uptake plus timescale separation and growth optimality.

## Proof sketch

For the minimal network the quasi-steady state is $V_y = \alpha\varepsilon V_p$: biomass production is limited by uptake. So $V_p = \frac{1}{\alpha\varepsilon}\frac{k_{\mathrm{cat}}y}{K_m + y}P$, which is proportional to $P$ with a saturating per-biomass rate, and then $\dot P = \varepsilon V_p$ is exactly $\mu(y)P$. Substrate is consumed at the uptake rate, which is the biomass rate divided by the yield.

## Sources

- Steffen Waldherr, Diego A. Oyarzún and Alexander Bockmayr, "Dynamic optimization of metabolic networks coupled with gene expression", *Journal of Theoretical Biology* 365 (2015), 469–485, <https://doi.org/10.1016/j.jtbi.2014.10.035>. Preprint version: arXiv:1309.4936 (2013), Proposition 2 (Appendix D, Eqs. (92)–(94), in the numbering of version 2), <https://doi.org/10.48550/arXiv.1309.4936>.
