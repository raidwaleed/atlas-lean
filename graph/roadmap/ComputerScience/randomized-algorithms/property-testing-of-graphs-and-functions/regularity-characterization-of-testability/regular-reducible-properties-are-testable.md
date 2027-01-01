# Regular-reducible graph properties are testable

Every regular-reducible graph property is testable with two-sided error and a number of queries depending only on the proximity parameter, as on the linked testability page.

## Proof sketch

The reduction uses the common ordinary testing bound in the Expansion below. For proximity $\varepsilon>0$, write $e=\min(\varepsilon,1)$ and take $\delta=e/4$. Use regular-reducibility of $\mathcal P$ with a bound $r\ge 1$ and family $\mathcal R_n$. Under the common bound, distance estimation and uniform transfer give a single query budget for telling $e/4$-close from $3e/4$-far for all instances in these families, even as $n$ varies.

For each instance, independent repetitions and a majority vote reduce the error on promised inputs to at most $1/(3r)$. Accept if at least one majority reports “close”, rejecting if the family is empty. A member of $\mathcal P$ has at least one close witness, so only that vote needs to succeed. A graph $\varepsilon$-far from $\mathcal P$ is $e$-far from it and hence $3e/4$-far from every instance. In this case the union bound gives error at most $1/3$.

Alon, Fischer, Newman and Shapira (§6, proof of Theorem 2, second direction) bound the query count by a function of $\varepsilon$ alone using the bounds on the size and complexity of the family of instances. They state the resulting bound without the uniformity argument.

## Expansion

The remaining input is a common ordinary testing bound: for every integer $r\ge 1$ there is a function $q_r:(0,\infty)\to\mathbb N$ such that, for every $\delta>0$, every [regularity instance](regularity-instance.md) of complexity at most $r$ and every $n\ge 1$, the property of satisfying that instance on $n$ vertices has a two-sided $\delta$-tester using at most $q_r(\delta)$ queries. The bound must be independent of the densities and uniform over $1\le k\le r$ and $1/r\le\gamma\le 1$.

The [individual testing bound](satisfying-a-regularity-instance-is-testable.md) permits dependence on $\gamma$, which ranges over a real interval. The [editing threshold](near-instance-equipartition-is-close-to-the-instance.md) also depends on the target densities and that lemma assumes $k$ divides $n$. The [uniform transfer](uniform-tolerant-testing.md) applies once a common ordinary bound is available; it does not supply that bound.

## Depends on

- [Regular-reducible graph properties](regular-reducible-graph-property.md): the hypothesis.
- [Testable graph properties (two-sided error)](testable-graph-property.md): the conclusion.

## Proof depends on

- [Satisfying a regularity instance is testable](satisfying-a-regularity-instance-is-testable.md): for each instance separately; the common query bound remains to be established.
- [Testable graph properties have constant-query distance estimation](testable-properties-admit-distance-estimation.md): the individual tolerant bounds for all nonuniformly testable properties.
- [Uniform tolerant testing from a common query bound](uniform-tolerant-testing.md): the same tolerant query budget for all the instances, conditional on a common ordinary bound.
- [Majority-vote amplification at any advantage](../../../../Probability/concentration-inequalities/majority-vote-amplification/majority-vote-amplification-at-any-advantage.md): the majority vote over repetitions.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the union bound over the finite family.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: the proof of Theorem 2 in Section 6, second direction (from regular-reducible to testable), with Definition 2.6, Theorem 1 and Theorem 3. The source writes the repetition as a majority vote without naming a bound for it.
