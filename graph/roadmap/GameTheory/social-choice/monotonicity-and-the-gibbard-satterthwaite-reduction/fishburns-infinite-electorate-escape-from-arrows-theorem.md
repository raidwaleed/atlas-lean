# Fishburn's infinite-electorate escape from Arrow's theorem

With infinitely many voters, the conditions of Arrow's theorem can all be met: some social welfare function is Pareto, independent of irrelevant alternatives and not dictatorial.

Let $V$ be an infinite set of voters and $A$ a set of at least two alternatives. A *profile* assigns to each voter a strict total order on $A$, and a [social welfare function](../arrow-s-impossibility-theorem/social-welfare-function.md) assigns to every profile a social strict total order on $A$. Then there is a social welfare function that satisfies the [Pareto condition](../arrow-s-impossibility-theorem/is-pareto.md) and [independence of irrelevant alternatives](../arrow-s-impossibility-theorem/is-iia.md) and has no [dictator](../arrow-s-impossibility-theorem/is-dictator.md).

## Proof sketch

Extend the cofinite filter on $V$ to a nonprincipal ultrafilter $\mathcal U$ and rank $a$ above $b$ when the voters doing so form a member of $\mathcal U$. Ultrafilter properties make the induced relation a strict total order (intersections of decisive sets are decisive) and Pareto (the whole electorate is in $\mathcal U$); IIA holds by construction. A dictator $i$ means $\{i\} \in \mathcal U$, i.e. principality.

## Remarks

The source's claims beyond the statement above.

- The source states Fishburn's theorem for an infinite set of voters, a finite set of at least three alternatives and unrestricted domain, and gives a social welfare function that satisfies unanimity and independence and has no dictator (Eastaugh, §1, Theorem 1.2).
- Eastaugh reports the ultrafilter analysis of Kirman and Sondermann. A coalition is decisive if, for all alternatives $a$ and $b$ and every profile, society prefers $a$ to $b$ whenever all its members do. For unrestricted domain and a finite set of at least three alternatives, the decisive coalitions of a social welfare function that satisfies unanimity (the Pareto condition) and independence form an ultrafilter on the voters, and it is principal exactly when the function is dictatorial (§1). In the other direction, an ultrafilter on the voters defines [ultrafilter aggregation](../ultrafilter-aggregation-of-strict-preferences/aggregate.md): society prefers $a$ to $b$ exactly when the voters preferring $a$ to $b$ form a member of the ultrafilter.

## Sources

- Peter C. Fishburn, "Arrow's Impossibility Theorem: Concise Proof and Infinite Voters", Journal of Economic Theory, 1970.
- Benedict Eastaugh, "Arrow's theorem, ultrafilters, and reverse mathematics", arXiv:2306.06471v2, §1, Theorems 1.2 and 1.3 and the text before them. <https://arxiv.org/abs/2306.06471v2>
