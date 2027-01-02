# Seasonal model of brucellosis in livestock and humans

Sheep and cattle are susceptible $S$, exposed $E$, infected $I$ or vaccinated $V$; humans are susceptible $S_h$, acutely infected $I_{ha}$ or chronically infected $I_{hc}$. Time is measured in seasons. The transmission rates from livestock to livestock and from livestock to humans have the period $4$:

$$
\beta(t)=\alpha\bigl[1+b\sin(\tfrac{\pi}{2}t+c)\bigr],\qquad \beta_h(t)=\alpha_h\bigl[1+b_h\sin(\tfrac{\pi}{2}t+c_h)\bigr].
$$

The *seasonal brucellosis model with livestock vaccination* is the system

$$
\begin{aligned}
\dot S &= A - \beta(t) S (E + I) - (\mu + \nu) S + \delta V, & \dot S_h &= B - \beta_h(t) S_h (E + I) + \omega_h\eta I_{ha} - \mu_1 S_h,\\
\dot E &= \beta(t)(S + \epsilon V)(E + I) - (\lambda + \mu) E, & \dot I_{ha} &= \beta_h(t) S_h (E + I) - \omega_h I_{ha} - \mu_1 I_{ha},\\
\dot I &= \lambda E - (\mu + f) I, & \dot I_{hc} &= \omega_h(1-\eta) I_{ha} - \mu_1 I_{hc},\\
\dot V &= \nu S - (\mu + \delta) V - \epsilon\beta(t) V (E + I). & &
\end{aligned}
$$

Here $A$ and $B$ are the recruitment of livestock and of humans, $\nu$ the vaccination rate, $\delta$ the waning of the vaccine, $\epsilon$ its failure factor, $\lambda$ the progression from exposed to infected, $\mu$ and $\mu_1$ the natural death rates, $f$ the culling of infected animals, $\omega_h$ the rate at which the acute phase ends, and $\eta$ the part of it that ends without a chronic infection.

The parameters are real numbers. The recruitments and the rates $A,B,\alpha,\alpha_h,\lambda,\mu,\mu_1,\omega_h,\nu,\delta,f$ are nonnegative, and $\epsilon,\eta,b,b_h\in[0,1]$, so $\beta$ and $\beta_h$ are nonnegative; $c$ and $c_h$ are any real numbers. Results on the model state the further conditions that they use.

The four equations for $(S,E,I,V)$ do not contain the human variables. They form the *livestock subsystem*, on $X=[0,\infty)^4$. Humans do not transmit the infection. For $\mu>0$ the *disease-free state* of the livestock subsystem is the point

$$
P_0=(S^*,0,0,V^*),\qquad S^*=\frac{A(\mu+\delta)}{\mu(\mu+\nu+\delta)},\qquad V^*=\frac{A\nu}{\mu(\mu+\nu+\delta)} .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Compare the equations and the ranges of the parameters with the cited article. The ranges are fixed on this page.

## Sources

- P. Lou, L. Wang, X. Zhang, J. Xu, K. Wang, "Modelling Seasonal Brucellosis Epidemics in Bayingolin Mongol Autonomous Prefecture of Xinjiang, China, 2010–2014", BioMed Research International (2016) 5103718, Section 2, models (1)–(4), <https://doi.org/10.1155/2016/5103718> (not read; unverified), for the model.
