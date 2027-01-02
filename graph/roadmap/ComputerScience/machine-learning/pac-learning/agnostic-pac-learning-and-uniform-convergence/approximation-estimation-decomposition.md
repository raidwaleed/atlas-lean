# Approximation error of a hypothesis class

Let $F$ be a set of hypotheses, $Z$ a measurable space of examples, $D$ a probability measure on $Z$ and
$\ell : F \times Z \to \mathbb{R}$ a loss. The [expected risk](../../generalization-bounds-and-concentration/risk.md)
of $h \in F$ is $L_D(h) = \int_Z \ell(h, z)\, dD(z)$, a real number; the integral is taken to be $0$ when
$\ell(h, \cdot)$ is not integrable under $D$.

Let $H \subseteq F$ be a nonempty hypothesis class whose risks $L_D(h)$, $h \in H$, are bounded below. The
*approximation error* of $H$ is

$$
\varepsilon_{\mathrm{app}}(H) = \inf_{h \in H} L_D(h).
$$

By convention, $\varepsilon_{\mathrm{app}}(H) = 0$ when $H$ is empty or its risks are not bounded below.

See [Mem lower Bounds risk image](mem-lower-bounds-risk-image.md) for a condition on the losses under which the
risks of a class are bounded below, [Estimation error of a hypothesis in a class](estimation-error.md) for the
other term in the risk of a learner's output in $H$, and
[Risk approximation estimation decomposition](risk-approximation-estimation-decomposit.md) for the sum of the two.

## Remarks

The approximation error depends on $H$, $\ell$ and $D$, not on a sample. It is the infimum of the risks
themselves, not the difference between this infimum and the infimum of the risks over a larger set of hypotheses.

For a nonempty class $H$ whose risks are bounded below, the infimum need not be attained by a hypothesis in $H$.
When it is attained, it is the minimum of the risks of $H$; see [Approximation Error eq risk iff](approximation-error-eq-risk-iff.md).

If $H \subseteq K \subseteq F$, where $H$ is nonempty and the risks of $K$ are bounded below, then
$\varepsilon_{\mathrm{app}}(K) \le \varepsilon_{\mathrm{app}}(H)$; see
[Approximation Error le of subset](approximation-error-le-of-subset.md).

These remarks are not part of the definition.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 5.2 (error decomposition into approximation and estimation errors). <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
