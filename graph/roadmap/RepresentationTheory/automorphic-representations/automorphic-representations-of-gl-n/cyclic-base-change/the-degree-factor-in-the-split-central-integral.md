# The degree factor in the split central integral

Let $A=\mathbb R_{>0}$ and normalize its multiplicative Haar measure by $d^\times a=d(\log a)$. Fix an integer $\ell\ge1$ and a continuous unitary character $\mu$ of $A$. Put $\mu_E(a)=\mu(a^\ell)$. Suppose $P_F,P_E:A\to\mathbb C$ are integrable and

$$
P_F(a^\ell)=P_E(a)\qquad\text{for almost every }a.
$$

Then

$$
\int_A \mu(a')P_F(a')\,d^\times a'
=\ell\int_A \mu_E(a)P_E(a)\,d^\times a.
$$

The equality of the two functions after substitution may be known only for weighted sums, with no matching between individual summands.

## Depends on

- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [An integrable function](../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Translation invariance of Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md)
- [Natural powers of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md), on real arguments.
- [Real-line integral under scalar dilation](../../../../MeasureTheory/haar-measure/real-line-integral-under-scalar-dilation.md)

## Expansion

The substitution $a'=a^\ell$ gives $\log a'=\ell\log a$. Thus $d^\times a'=\ell\,d^\times a$ under this substitution. In the opposite direction the pushforward of $d^\times a$ has density $1/\ell$ relative to $d^\times a'$. The same calculation works with both characters inverted.

## Sources

- The statement and argument are derived here.
