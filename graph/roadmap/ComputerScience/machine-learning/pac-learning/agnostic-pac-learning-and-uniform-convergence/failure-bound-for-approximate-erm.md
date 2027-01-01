# Failure bound for approximate empirical risk minimization

Let $Z$ be a measurable space, $C$ a nonempty hypothesis class and $\ell$
a real loss nonnegative on $C\times Z$. Write $L_S$ and $L_D$ for [empirical](../../generalization-bounds-and-concentration/empirical-risk.md)
and [expected risk](../../generalization-bounds-and-concentration/risk.md). Suppose $C$ has the [uniform convergence property](uniform-convergence-property-and-eps-representative-samples.md) with
sample complexity $m^{UC}$. Take $\varepsilon,\delta\in(0,1)$, $\eta\ge 0$
and an integer $m\ge 1$ with $m\ge m^{UC}(\varepsilon/2,\delta)$.

Let $A\colon Z^m\to C$ satisfy $L_S(A(S))\le L_S(h)+\eta$ for every sample
$S\in Z^m$ and every $h\in C$. For every probability distribution $D$ on
$Z$, the losses $\ell(h,\cdot)$ for $h\in C$ are integrable under $D$.
This includes the loss of every output $A(S)$, even for tuples $S$ in
null sets. With $(D^m)^*$ denoting the outer measure of the product law
of $m$ independent draws from $D$,

$$
(D^m)^*\!\left(\left\{S\in Z^m :
 L_D(A(S))>\inf_{h\in C}L_D(h)+\varepsilon+\eta
\right\}\right)\le\delta.
$$

Neither the rule nor its failure set needs to be measurable. The [risk
infimum](approximation-estimation-decomposition.md) need not be attained.

## Proof sketch

Let $E\subseteq Z^m$ be the set of $\varepsilon/2$-representative samples. By the uniform convergence property $E$ is
measurable and $D^m(E)\ge 1-\delta>0$. So there is an $\varepsilon/2$-representative sample, and $\ell(h,\cdot)$ is
integrable under $D$ for every $h\in C$.

Let $S\in E$. Then $L_D(A(S))\le L_D(h)+\varepsilon+\eta$ for every $h\in C$, by
[Approximate empirical risk minimization on a representative sample](approximate-erm-on-a-representative-sample.md) for
$\varepsilon/2$. So $L_D(A(S))-\varepsilon-\eta$ is a lower bound of the risks of $C$, and
$L_D(A(S))\le\inf_{h\in C}L_D(h)+\varepsilon+\eta$ ([Lower bounds pass to the infimum](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/lower-bounds-pass-to-the-infimum.md)).

Hence the failure set lies in the complement of $E$, which has probability at most $\delta$, and the bound follows from the
[monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md).

## Sources

The result is derived here using the linked definitions of risk and
uniform convergence.
