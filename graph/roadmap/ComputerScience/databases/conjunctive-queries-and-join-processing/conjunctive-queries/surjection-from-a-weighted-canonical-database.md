# A surjection from a weighted canonical database test

Let $Q,Q'$ be conjunctive queries over a common finite schema, without constants or inequalities, with ordered heads of the same arity. Every head variable must occur in the body. Repeated body atoms count separately. Put $m=\max(|\operatorname{body}(Q)|,|\operatorname{body}(Q')|)$, counting occurrences. Replace each variable of $Q$ by a distinct value. Let $S$ be the set of resulting body facts and $t$ the resulting head tuple.

Suppose the answer multiplicities of $Q$ and $Q'$ at $t$ agree for every choice of weights $1,\ldots,m+1$ on $S$, with zero weights elsewhere. Then there is a surjection from the variables of $Q'$ onto those of $Q$ that takes the ordered head of $Q'$ to the ordered head of $Q$ and takes its body to that of $Q$ as a multiset.

This is a one-sided test: it uses only the support obtained from $Q$. It includes the empty head and bodies made up entirely of nullary atoms.

## Depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [Canon DB](conjunctive-queries-and-the-chandra-merlin-theor/canon-db.md), the canonical database of a query without constants

## Proof depends on

- [Recovering fact counts from bounded bag weights](fact-counts-from-bounded-bag-weights.md)

## Expansion

Track the count vector of the assignment used to construct the database. For each variable of $Q$, use an argument position of a fact with positive count to find a preimage.

## Sources

Derived here. For the bag-equivalence theorem, see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Theorem 5.2, p. 65.
