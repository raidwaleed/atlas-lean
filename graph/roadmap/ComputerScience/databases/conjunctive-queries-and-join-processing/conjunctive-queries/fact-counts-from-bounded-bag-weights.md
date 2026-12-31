# Recovering fact counts from bounded bag weights

Let $Q,Q'$ be conjunctive queries over a common finite schema, without constants or inequalities, with ordered heads of the same arity. Every head variable must occur in the body. Repeated body atoms count separately. Let $m$ be the larger of the two body lengths. Fix a finite set $S$ of ground facts and an output tuple $t$ of the given arity.

Consider assignments sending the head to $t$ and each body atom into $S$. For such an assignment $\theta$, write $c_\theta(B)$ for the number of body positions sent to $B\in S$. The following conditions are equivalent:

- On every bag database supported exactly on $S$ with weights in $\{1,\ldots,m+1\}$, the two answer multiplicities at $t$ agree.
- For each vector $c\in\{0,\ldots,m\}^S$, the two queries have equally many such assignments with $c_\theta=c$.

For $S=\varnothing$ there is just one weight vector and one count vector. An empty body has a single empty assignment and contributes the empty product.

## Depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)

## Proof depends on

- [A polynomial has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Expansion

Group assignments by count vector. Apply the univariate root bound one fact at a time to the difference of the two multiplicity polynomials.

## Sources

Derived here. For the bag-equivalence theorem, see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Theorem 5.2, p. 65.
