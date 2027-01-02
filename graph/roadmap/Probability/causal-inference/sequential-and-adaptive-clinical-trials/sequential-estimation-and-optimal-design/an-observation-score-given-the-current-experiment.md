# An observation score given the current experiment

Under hypothesis $i$ in the adaptive experiment model, take measurable real scores $g_e$ with $\int |g_e|\,dP_i^e<\infty$ for each experiment. Write $m_e=\int g_e\,dP_i^e$. For $t\ge1$, $V_t=g_{U_t}(Y_t)$ is integrable and

$$\mathbb E_i[V_t\mid\mathcal F_{t-1}\vee\sigma(U_t)]=m_{U_t}\quad\text{almost surely}.$$

Given $U_t$, $V_t$ is independent of the preceding history.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional independence given a discrete variable](../../../nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md): test each event of the preceding history against each Borel set of scores.

## Proof depends on

- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): take a past event $B$ and apply the model first to a general observation set and then to the entire observation space.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the unit indicator integrates to the mass of its set.
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md): extend the event identity to nonnegative simple functions of the observation.
- [Approximation of nonnegative measurable functions by simple functions](../../../../MeasureTheory/integration/approximation-by-simple-functions/exists-monotone-tendsto.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): pass to nonnegative scores, then use the positive and negative parts of each $g_e$.
- [Uniqueness of the conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md): the finite-valued candidate $m_{U_t}$ is measurable for the conditioning field and has the required integrals.

## Expansion

For $B\in\mathcal F_{t-1}$ and measurable $C$,

$$\mathbb P_i(B,U_t=e,Y_t\in C)=\mathbb E_i[\mathbf1_B q_t(e\mid H_{t-1})]P_i^e(C)=\mathbb P_i(B,U_t=e)P_i^e(C).$$

Use $C=g_e^{-1}(S)$ for a Borel set $S$ and compare with $B=\Omega$. This gives conditional independence without dividing by the mass of an unused experiment. Integrating $|g_e|$ and summing over the finite experiment set gives integrability. Integrating $g_e$ gives the candidate mean on each $B\cap\{U_t=e\}$. Disjoint unions of these slices, with a different past event allowed for each $e$, form a σ-field containing and contained in $\mathcal F_{t-1}\vee\sigma(U_t)$.

## Sources

- The result is derived here.
