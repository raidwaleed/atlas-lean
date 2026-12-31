# Uniform convergence for a singleton class

Fix a hypothesis $h$ and a loss $\ell$ with values in $[0,1]$ for which $\ell(h,\cdot)$ is measurable. The class $\{h\}$ has the [uniform convergence property](uniform-convergence-property-and-eps-representative-samples.md) with sample complexity

$$
m^{\mathrm{UC}}_{\{h\}}(\varepsilon,\delta)=\left\lceil\frac{\ln(2/\delta)}{2\varepsilon^2}\right\rceil .
$$

With this sample complexity, the associated accuracy function $\varepsilon(m,\delta)=\min\{\varepsilon\in(0,1):m^{\mathrm{UC}}_{\{h\}}(\varepsilon,\delta)\le m\}$ satisfies

$$
\varepsilon(m,\delta)=\sqrt{\frac{\ln(2/\delta)}{2m}}
$$

for every $m\ge 1$ and $\delta\in(0,1)$ with $\ln(2/\delta)<2m$, the condition under which the minimum is attained in $(0,1)$.

## Depends on

- [Uniform convergence property and eps-representative samples](uniform-convergence-property-and-eps-representative-samples.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §7.3, p. 89. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Author copy of Shalev-Shwartz and Ben-David (2014), `understanding-machine-learning-theory-algorithms.pdf`, SHA-256 5ad0c69c922e47e423f6b469e8cfbaf07beae6933185af746b670911a8d163f2, read; the locator follows its printed pages.
