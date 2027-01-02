# Reindexing bag valuations under a query isomorphism

Let $Q,Q'$ be conjunctive queries over a common finite schema, without constants or inequalities, with ordered heads of the same arity. Every head variable must occur in the body. Repeated body atoms count separately. Let $h$ be an isomorphism from $Q$ to $Q'$. For any finite bag database $D$ and output tuple $t$, the map $\theta'\mapsto\theta'\circ h$ is a bijection from the satisfying assignments of $Q'$ with output $t$ to those of $Q$ with output $t$. It preserves the number of body positions sent to each ground fact, and hence the product of their weights. In particular $M_{Q'}(D,t)=M_Q(D,t)$.

## Depends on

- [Isomorphism of conjunctive queries with repeated atoms](isomorphism-of-conjunctive-queries-with-repetitions.md)
- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)

## Proof depends on

None.

## Expansion

Use the inverse bijection on variables for the reverse map and check preservation of repeated head positions and repeated body atoms separately.

## Sources

Derived here. For the bag-equivalence theorem, see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Theorem 5.2, p. 65.
