# Disease risk with death as a competing risk

Let $\lambda_\alpha(u)$ be the disease hazard and $\lambda_{\mathrm{death}}(u)$ the death hazard of an individual at age $u \geq \tau$, both integrable on $[\tau, t]$ for every $t \geq \tau$. Put $\beta = \lambda_\alpha + \lambda_{\mathrm{death}}$ and

$$S_\beta(u) = \exp\Bigl(-\int_\tau^u \beta(s)\,ds\Bigr) .$$

For ages $\tau \leq a \leq t$, the disease risk accrued from age $a$ to age $t$ is the cumulative incidence

$$\int_a^t \lambda_\alpha(u)\,S_\beta(u)\,du .$$

For $a = \tau$ it is called the disease risk by age $t$.

Let $\tau = c_0 < c_1 < \dots < c_N$ be a grid of ages with $N \geq 0$. Suppose that, for $1 \leq j \leq N$, $\lambda_\alpha$ is constant equal to $\alpha_j$ and $\beta$ is constant equal to $\beta_j > 0$ on the interval $(c_{j-1}, c_j]$. Then:

1. For $1 \leq j \leq N$ and $t \in (c_{j-1}, c_j]$,

    $$\int_{c_{j-1}}^t \lambda_\alpha(u)\,S_\beta(u)\,du = \frac{\alpha_j}{\beta_j}\bigl(S_\beta(c_{j-1}) - S_\beta(t)\bigr) .$$

2. For $1 \leq j \leq N$,

    $$S_\beta(c_j) = S_\beta(c_{j-1})\,e^{-\beta_j (c_j - c_{j-1})} .$$

3. For $0 \leq k \leq N$, the disease risk by age $c_k$ is

    $$\int_\tau^{c_k} \lambda_\alpha(u)\,S_\beta(u)\,du = \sum_{j=1}^k \frac{\alpha_j}{\beta_j}\bigl(S_\beta(c_{j-1}) - S_\beta(c_j)\bigr) .$$

See [Posterior survival and hazard of a possible carrier](posterior-survival-and-hazard-of-a-possible-carrier.md) for the disease-onset hazard given the family history and being disease-free at age $\tau$, and [Competing-risk absolute risk from cause-specific hazards, with baseline calibration](../../../polygenic-scores/genomic-prediction-from-summary-statistics/absolute-risk-models-with-polygenic-scores/absolute-risk-eq-integral-and-baseline-c.md) for conditions under which a cumulative incidence of this form is the probability of developing the disease.

## Remarks

The declaration also takes real rate functions $\lambda_\alpha$ and $\lambda_{\mathrm{death}}$ that are negative somewhere or not integrable after the age $c_N$, as long as $\lambda_\alpha = \alpha_j$ and $\lambda_\alpha + \lambda_{\mathrm{death}} = \beta_j > 0$ on the intervals of the grid.

The source's claims beyond the statement above. Let the two hazards be nonnegative, and let $T^*$ be the earlier of disease onset and death. Death precludes disease, so under the conditions of the second page linked above, taken with coefficient vector $0$ and baseline hazard $\lambda_\alpha$, for an individual who is alive and disease-free at age $\tau$, the probability of developing the disease by age $t$ is the disease risk by age $t$, where $S_\beta(u)$ is the probability of being alive and disease-free at age $u$. If $\beta$ is integrable on $[\tau, u]$ for every $u < T$ and $\int_\tau^u \beta(s)\,ds \to \infty$ as $u \to T$ for a finite age $T$, the same holds with $S_\beta = 0$ from $T$ on.

This includes the following case. Given the family history and that the individual is alive and disease-free at age $\tau$, the age at which the disease would begin if the individual did not die first and the age at death are independent and have the nonnegative hazards $\lambda_\alpha$ and $\lambda_{\mathrm{death}}$, and the disease develops exactly if the first of these ages comes before the second. Then $S_\beta(u)$ is the probability of being alive and disease-free at age $u$, and the disease risk by age $t$ is the probability of developing the disease by age $t$. For every age $t$ such that both hazards are integrable on $[\tau, t]$, this case meets the conditions of the second page linked above. The case is not quoted from the source and is not part of the formal statement.

For nonnegative integrable hazards, ignoring death (using $1 - \exp\bigl(-\int_\tau^t \lambda_\alpha(u)\,du\bigr)$ alone) never understates the risk by age $t$, and the difference does not decrease with age.

## Proof sketch

(outline; not compared with the source's proof)

For hazards that meet the conditions of the probability reading under Remarks, disease occurs in $(u, u + du)$ before death iff the individual is alive and disease-free at $u$ and the disease event occurs then, which has probability $S_\beta(u)\lambda_\alpha(u)\,du$. On an interval with constant hazards $S_\beta(u) = S_\beta(c_{j-1})e^{-\beta_j(u - c_{j-1})}$, and integrating the exponential gives the closed form.

## Sources

- G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family history in genetic disease in the presence of competing risks", Computational and Mathematical Methods in Medicine 2017 (2017) 9193630, <https://doi.org/10.1155/2017/9193630>, PMCID PMC5700554. Section 2.3, Lemma 3 (Equation (12)) and the step-by-step computation that follows it.
