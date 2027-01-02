# Optimal control of HIV pre-exposure prophylaxis

Stochastic models of HIV transmission in which a planner chooses an adapted rate of pre-exposure prophylaxis (PrEP) to minimise expected infections plus treatment cost, solved by the stochastic maximum principle, with budget constraints handled by deterministic or random Lagrange multipliers.

- [Optimal PrEP rate in the stochastic HIV model with pre-exposure prophylaxis](optimal-prep-rate-in-the-stochastic-hiv-model.md)
- [Lagrange multipliers for stochastic control with an expected-value equality constraint](lagrange-multipliers-for-an-expected-equality-constraint.md)
- [Stochastic Lagrange multipliers for stochastic control with an almost-sure equality constraint](lagrange-multipliers-for-an-almost-sure-equality-constraint.md)
- [Lagrange multipliers for stochastic control with an expected-value inequality constraint](lagrange-multipliers-for-an-expected-inequality-constraint.md)
- [Stochastic Lagrange multipliers for stochastic control with an almost-sure inequality constraint](lagrange-multipliers-for-an-almost-sure-inequality-constraint.md)

The Lagrange theorems are the stochastic analogue of weak duality: if the penalised optimum is feasible and its own penalty is zero, no feasible control can beat it. It beats every control on the penalised objective, and on the feasible set the penalty vanishes for an equality constraint and is at most zero for a constraint $\mathbb{E}\big[\int_0^T M\,dt\big] \le 0$ or $\int_0^T M\,dt \le 0$ with a nonnegative multiplier. The theorems ask for equality in the constraint at the penalised optimum, which makes its penalty zero. A budget such as $S(t)u(t) \le \mathcal{V}$ is handled this way after relaxing it to an expected or pathwise integral constraint.
