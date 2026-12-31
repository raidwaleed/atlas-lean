# Risk approximation estimation decomposition

Let $F$ be a set of hypotheses, $Z$ a measurable space of examples, $D$ a probability measure on $Z$ and
$\ell : F \times Z \to \mathbb{R}$ a loss. Write $L_D(h) = \int_Z \ell(h, z)\, dD(z)$ for the
[expected risk](../../generalization-bounds-and-concentration/risk.md) of $h \in F$; the integral is taken to be
$0$ when $\ell(h, \cdot)$ is not integrable under $D$. Let $H \subseteq F$ be a hypothesis class whose risks
$L_D(h)$, $h \in H$, are bounded below, and let a learner assign to every sample $S$ a hypothesis $h_S \in H$. Then,
for every sample $S$,

$$
L_D(h_S) = \varepsilon_{\mathrm{app}}(H) + \varepsilon_{\mathrm{est}}(h_S)
\qquad\text{and}\qquad
\varepsilon_{\mathrm{est}}(h_S) \ge 0,
$$

where $\varepsilon_{\mathrm{app}}(H) = \inf_{h \in H} L_D(h)$ is the
[approximation error](approximation-estimation-decomposition.md) of $H$, which does not depend on the sample, and
$\varepsilon_{\mathrm{est}}(h_S) = L_D(h_S) - \varepsilon_{\mathrm{app}}(H)$ is the
[estimation error](estimation-error.md) of $h_S$ relative to $H$. For any given sample $S$ the class $H$ is
nonempty, since it contains $h_S$.

## Remarks

The identity is also called the approximation-estimation or bias-complexity decomposition. The names are not part
of the formal statement.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 5.2 (error decomposition into approximation and estimation errors). <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
