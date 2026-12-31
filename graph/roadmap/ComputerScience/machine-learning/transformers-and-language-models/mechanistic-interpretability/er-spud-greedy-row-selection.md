# Greedy selection of independent ER-SpUD candidates

Let $p,n$ be nonnegative integers and $S$ a finite set of vectors in $\mathbb R^p$ with a
fixed strict total order $\prec$ for breaking ties. List each element of $S$ once in nondecreasing
order of the number of nonzero coordinates, sorting each tied group by $\prec$.

Start with the empty list of selected rows. Visit the candidates in the order just specified.
Append a candidate when the list has length less than $n$ and the candidate lies outside the
real linear span of the rows already selected; otherwise leave the list unchanged. The empty
list spans $\{0\}$. Return the list in append order after the scan, without imposing a rank
condition on $S$.

See [Size and independence of the ER-SpUD output under a rank bound](er-spud-output-under-a-rank-bound.md)
for the guarantee when the candidates span enough dimensions.

## Remarks

With $n=0$ no row is appended. With $S=\varnothing$ there is nothing to scan, and for $p=0$
the only possible candidate is the zero vector, which is already in the initial span.
These observations are not part of the definition.

## Sources

- D. A. Spielman, H. Wang, and J. Wright, “Exact Recovery of Sparsely-Used Dictionaries,” Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, published proceedings version, Section 5.2, algorithm Greedy, steps 1–2, p. 37.7. https://proceedings.mlr.press/v23/spielman12.html
