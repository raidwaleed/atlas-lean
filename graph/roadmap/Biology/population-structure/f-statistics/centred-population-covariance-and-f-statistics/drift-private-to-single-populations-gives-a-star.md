# Drift private to single populations gives a star

Consider a real-valued, square-integrable [drift model](../patterson-s-f-statistics/drift-model.md) on a finite set $P$ of $n \ge 2$ populations, with
lineage weights $w(i, e)$ and drift lengths $\ell_e$. Suppose that for every edge $e$ with $\ell_e > 0$ there are a population
$i_e$ and a number $c_e$ with $w(j, e) = c_e$ for all $j \ne i_e$. Let

$$
s_i = \sum_{e:\ \ell_e > 0,\ i_e = i} \bigl(w(i, e) - c_e\bigr)^2\, \ell_e .
$$

Then $s_i \ge 0$ and the [$f_2$ statistics](../patterson-s-f-statistics/f2.md) are $f_2(i, j) = s_i + s_j$ for all $i \ne j$. So the model has the $f_2$ matrix of a
[star tree with the pendant lengths $s_i$](f-equivalence-classes-of-drift-models.md).

For example, this holds for an admixture graph in which every edge of positive length leads to at most one of the populations of
$P$, whatever its admixture proportions are: then $c_e = 0$.

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md), for star trees and the criterion $f_2(i,j)=s_i+s_j$

## Proof depends on

- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [Drift lengths are nonnegative](../patterson-s-f-statistics/len-nonneg.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
