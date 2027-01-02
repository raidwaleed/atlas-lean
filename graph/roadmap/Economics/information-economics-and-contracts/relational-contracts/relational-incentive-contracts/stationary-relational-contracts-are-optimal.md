# Stationary relational contracts are optimal

In [relational contracts](relational-contracts-between-a-principal-and-an-agent.md), call a contract *stationary* if there are $w \in \mathbb{R}$, $b : \Phi \to \mathbb{R}$ and $e : \Theta \to \mathcal E$ such that, almost surely on the equilibrium path, the agent accepts at every date with $W_t = w + b(\varphi_t)$ and $e_t = e(\theta_t)$, and *strongly optimal* if its continuation from every public history is optimal. Then:

1. if in some optimal contract the agent accepts the first offer, some stationary contract is optimal;
2. for every optimal stationary contract there is a strongly optimal stationary contract with the same equilibrium behavior.

The condition on the first offer in item 1 is added here. Without it the item is false: when no self-enforcing contract has any trade, a contract in which the agent rejects every offer is optimal, but no stationary contract is self-enforcing. The condition holds for every optimal contract with expected joint surplus above $\bar s$, because after a rejected first offer the continuation, itself self-enforcing, would need a still higher surplus.

## Depends on

- [Relational contracts between a principal and an agent](relational-contracts-between-a-principal-and-an-agent.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section II, Definition 1, Theorem 2 and Corollary 1, with proofs in the Appendix (Lemma 1).
