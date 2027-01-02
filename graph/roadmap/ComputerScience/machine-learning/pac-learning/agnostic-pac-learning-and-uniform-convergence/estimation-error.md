# Estimation error of a hypothesis in a class

Let $F$ be a set of hypotheses, $Z$ a measurable space of examples, $D$ a probability measure on $Z$ and
$\ell : F \times Z \to \mathbb{R}$ a loss. The [expected risk](../../generalization-bounds-and-concentration/risk.md)
of $h \in F$ is $L_D(h) = \int_Z \ell(h, z)\, dD(z)$, a real number; the integral is taken to be $0$ when
$\ell(h, \cdot)$ is not integrable under $D$.

Let $H \subseteq F$ be a hypothesis class whose risks $L_D(h)$, $h \in H$, are bounded below, and let
$\varepsilon_{\mathrm{app}}(H) = \inf_{h \in H} L_D(h)$ be its
[approximation error](approximation-estimation-decomposition.md). The *estimation error* of a hypothesis
$h \in H$ relative to $H$ is

$$
\varepsilon_{\mathrm{est}}(h) = L_D(h) - \varepsilon_{\mathrm{app}}(H).
$$

In particular, $\varepsilon_{\mathrm{est}}(h) \ge 0$, since $\varepsilon_{\mathrm{app}}(H)$ is a lower bound of the
risks of $H$. When the risks of $H$ are not bounded below, $\varepsilon_{\mathrm{app}}(H) = 0$ by convention, so
$\varepsilon_{\mathrm{est}}(h) = L_D(h)$, which can be negative.

See [Risk approximation estimation decomposition](risk-approximation-estimation-decomposit.md) for the risk of a
learner's output in $H$ as the sum of the two errors.

## Remarks

The estimation error of the output $h_S \in H$ of a learner on a sample $S$ is $\varepsilon_{\mathrm{est}}(h_S)$. It
depends on the sample through $h_S$ alone. This is not part of the definition.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 5.2 (error decomposition into approximation and estimation errors). <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
