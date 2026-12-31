# Factorization of the epidemiological pseudo-likelihood and its posterior

In a finite
sampled outbreak, `α θ i` is the closest sampled ancestor, `κ θ i ≥ 1` the number of infection
generations separating them, `t i` the integer collection date, and `infection θ i` the augmented
integer infection date. The parameter `θ` jointly indexes ancestries, generation counts,
infection dates, mutation probability `μ θ` and sampling probability `π θ`; `prior` is their
joint prior. The ancestry relation is a rooted tree, expressed by `hroot` and `htree`.

The source uses a discrete-time stochastic model. The delay distributions `f` and `w` are
nonnegative summable probability mass functions on `ℤ`, each with total mass `1` and zero mass
on negative delays. Their generation-time convolution is discrete:
`w^(1) = w` and `w^(n+1)(d) = ∑' e : ℤ, w e * w^(n)(d - e)`.
The helper `generationDensity w n` represents `w^(n+1)`, so `κ θ i` generations use
`generationDensity w (κ θ i - 1)`. With `0 < π θ ≤ 1`, the non-index epidemiological factor is
`f (t i - infection θ i) * w^(κ θ i) (infection θ i - infection θ j) *
π θ * (1 - π θ)^(κ θ i - 1)` when `α θ i = some j`.
Its sampling factor is the geometric probability of `κ θ i - 1` unsampled intermediate cases
before one sampled case, the source's `NB(1 | κ θ i - 1, π θ)`.

The full pseudo-likelihood is the product of genetic and epidemiological factors. The supplied
genetic pseudo-likelihood is reused, with factor `1` when there is no available sequence
comparison. The index case contributes only its collection-delay probability. For a measurable
likelihood with nonzero finite evidence, the joint posterior is a probability measure with
density proportional to the pseudo-likelihood relative to the joint prior; the proportionality
constant is independent of `θ`.

**Interpretation.** Larger generation counts allow intermediates to be missing; the geometric factor penalises long gaps more strongly at higher sampling probabilities. The analysis treats both delay laws as known, a limitation for long asymptomatic carriage. Jombart et al. (2014) handle possible imports separately rather than modelling them in the tree: they leave ancestry unknown for outliers in a preliminary genetic-likelihood assessment. Rather than explicitly modelling imports, the authors marked cases with genetic log-likelihood influence above five times the average in a preliminary fit and left their ancestry unknown in the final fit. In most of their simulated settings they report recovering 70–90% of ancestries; inference was much harder without genetic information. These are simulation results, not guarantees of the factorisation.

## Sources

- T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson, *Bayesian reconstruction of disease outbreaks by combining epidemiologic and genomic data*, PLoS Computational Biology 10 (2014), e1003457, Methods, "Posterior distribution and full likelihood", "Genetic pseudo-likelihood" and "Epidemiological pseudo-likelihood", equations (3)–(7), https://doi.org/10.1371/journal.pcbi.1003457.
