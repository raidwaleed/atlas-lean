# Independence and triviality of the Bernoulli future

Let $A$ be a nonempty finite discrete alphabet, $p$ a probability law on $A$, and
$\mu=p^{\mathbb N}$ the
[product law](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
on $X=A^{\mathbb N}$ with indices starting at zero.
Use the [product σ-algebra](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
$\mathcal B$ or its $\mu$-[completion](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md),
writing $\mu$ also for the completed measure. Write $[E]$ for the class of an event $E$
modulo null sets and $\mathfrak B$ for the measure algebra.
The [left shift](../mixing/shift.md) $\sigma(x)_j=x_{j+1}$ acts by pullback $U[E]=[\sigma^{-1}(E)]$.

Suppose that for every integer $n\ge 0$ there is a product-measurable event $B_n$, which may
vary with $n$, such that $E$ and $(\sigma^n)^{-1}(B_n)$ agree almost everywhere. Every event
in the completion agrees almost everywhere with a product-measurable one, so this says that
$[E]\in U^n\mathfrak B$ for every $n\ge 0$. Then $E$ is independent of every product-measurable event $B$, and also of
every event $B$ in the completion:

$$
\mu(E\cap B)=\mu(E)\mu(B).
$$

The shift is **exact**: its [future tail](invertible-observations-and-the-future-tail.md)
in the measure algebra is

$$
\mathfrak D_\sigma=\bigcap_{n\ge 0}U^n\mathfrak B=\{[\varnothing],[X]\}.
$$

Each tail class is null or conull. This is equality modulo null sets, not a requirement
that each representative be literally empty or all of $X$. The conclusion holds even
when some letters have probability zero or just one letter has positive probability.

## Remarks

The conditions that $A$ is nonempty, finite and discrete describe the setting and are
not needed: the same statement holds for a probability measure $p$ on any measurable
space $A$. This is not part of the formal statement.

## Sources

Independence and exactness are derived here. External references on the pages linked
above are background only (not read; unverified).

## Related topics

- [Image of the Bernoulli shift pullback on measure classes](image-of-the-bernoulli-shift-pullback-on-measure-classes.md): the images $U^n\mathfrak B$ in terms of the coordinates $n,n+1,\ldots$
- [Kolmogorov's zero–one law for independent σ-algebras](../../../Probability/foundations/independence-and-zero-one-laws/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md), for an event itself measurable in the raw tail σ-algebra.
