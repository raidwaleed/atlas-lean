# Log-sum inequality for influences against damped influences

Let $E$ be a finite set, $0 < p < 1$, and $f = 1_A$ the indicator of a set $A \subseteq \{0, 1\}^E$. Write $\hat f(S)$, for $S \subseteq E$, for the [$p$-biased Fourier coefficients](../../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-coeff.md) of $f$, $\mathrm{Inf}_e = \mathbb{E}_p\lvert f(\omega^{e \to 1}) - f(\omega^{e \to 0})\rvert$ for the [influence](../../../osss-inequality-for-decision-trees/infl.md) of $e \in E$ under the $p$-biased product measure $\mu_p$ and $I = \sum_{e \in E} \mathrm{Inf}_e$. Let $D_e(\rho)$ be the [damped influence](fsm2-damp-weight.md) of $e$, and let $P = \{e \in E : \mathrm{Inf}_e > 0\}$. If $\rho > 0$ and $P$ is nonempty, then

$$\Big(\sum_{e \in P} \mathrm{Inf}_e\Big) \log \frac{\sum_{e \in P} \mathrm{Inf}_e}{\sum_{e \in P} D_e(\rho)} \le \sum_{e \in P} \mathrm{Inf}_e \log \frac{\mathrm{Inf}_e}{D_e(\rho)}.$$

If $P$ is nonempty, all influences and damped influences in these sums are positive, and so are the totals. If $P$ is empty, as for a constant $f$, both totals are $0$ and the ratio on the left is not defined. The inequality is then read as $0 \le 0$. The formal statement covers this case as well, with the conventions $0/0 = 0$ and $\log 0 = 0$.

The bound $\rho \le 1$, the hypercontractive exponent $q$ and the relation $\rho^2 = 4(q - 1)p(1-p)$ are not needed. That they can be dropped is derived here.

This is the log-sum inequality for the influences against the damped influences.
