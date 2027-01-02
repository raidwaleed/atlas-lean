# PAC bound for linearly combined model ensembles

Use the setting of the page on the [optimistic version-space algorithm](optimistic-version-space-algorithm-for-model-ensembles.md): $K$ base models combined through $d$-dimensional simplex features, horizon $H$, total rewards in $[0,1]$, and approximation error $\theta$ for the true environment $M^\ast$. Let $\varepsilon\in(0,1]$ and $\delta\in(0,1)$, and put

$$
T=1+\Bigl\lfloor\frac{dK\,\log(61\,dKH/\varepsilon)}{\log(5/3)}\Bigr\rfloor,\qquad
n_{\mathrm{eval}}=\Bigl\lceil\frac{32H^2}{\varepsilon^2}\log\frac{4T}{\delta}\Bigr\rceil,\qquad
n=\Bigl\lceil\frac{1800\,d^2KH^2}{\varepsilon^2}\log\frac{8dKT}{\delta}\Bigr\rceil .
$$

**Theorem.** With probability at least $1-\delta$ the algorithm with the sample sizes $n_{\mathrm{eval}}$ and $n$ stops after at most $T$ iterations and returns a policy $\pi$ with

$$
v^\pi\ge v^\ast-\varepsilon-(3\sqrt{dK}+2)H\theta .
$$

Then it has used at most

$$
T\,(n_{\mathrm{eval}}+n)=O\Bigl(\frac{d^3K^2H^2}{\varepsilon^2}\,\log\frac{2dKH}{\varepsilon}\,\log\frac{2dKH}{\varepsilon\delta}\Bigr)
$$

trajectories in $M^\ast$. The bound does not depend on the numbers of states and actions.

The bound counts only trajectories in the true environment. The optimization over the version space in each iteration is taken as given.

## Depends on

- [Optimistic version-space algorithm for linear combinations of base models](optimistic-version-space-algorithm-for-model-ensembles.md)

## Proof depends on

- [The version-space algorithm with accurate estimates stops after few iterations](iterations-of-the-version-space-algorithm-with-accurate-estimates.md)
- [The value gap of an optimistic model as a linear function of the mixing weights](value-gap-of-an-optimistic-model-as-a-linear-function.md), for the ranges of the variables
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

First compare the statement with the cited theorem, in particular its number of iterations. The proof is a union bound over the iterations. For $\hat Z_t$ it uses the $K^d$ matrices in $\mathcal W_0$ with entries $0$ and $1$, whose convex hull is $\mathcal W_0$.

The cited proof goes another way (proceedings supplement, §§A.1–A.2). To follow it, settle these steps one by one:

- *Simulation comparison.* Compare $M^\ast$ with $M(W^\ast)$ stage by stage and keep the reward errors of all $H$ stages; Lemma A.2 prints the reward error only once. The target is that $\pi_{W^\ast}$ loses at most $2H\theta$, that is $v^{\pi_{W^\ast}}\ge v^\ast-2H\theta$ (Corollary A.4).
- *Value loss of the optimistic choice.* Separate the decomposition of $v_W-v^{\pi_W}$ by stages (Lemma A.1) from its bound $\langle W_t-W^\ast,Z_{W_t}\rangle+H\theta$ at $W=W_t$ (Lemma A.3). The last term of the target $\eta_W$ is $r_H$, since $V_{W,H+1}=0$, so no state $s_{H+1}$ has to be observed.
- *Stop or explore* (Lemma A.5). Assume that $W^\ast$ is still in the version space, so that step 1 has a model to choose, and that $|\hat v_t-v^{\pi_t}|\le\frac\varepsilon4$. Separate the guarantee for the returned policy from the lower bound $v_{W_t}-v^{\pi_t}\ge\frac\varepsilon2+(3\sqrt{dK}+1)H\theta$ when the test fails.
- *Concentration* (Lemmas A.8 and A.9). The choice $W_t$ and the policy $\pi_t$ depend on the earlier batches, so apply each bound to one batch conditionally on the past of that batch. Use Hoeffding's inequality for $\hat v_t$ and for $\hat y_t$. For $\hat Z_t$ try [Bernstein's inequality](../../../../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-bernstein.md) in dimension one, for each centred entry and for its negative, with a [union bound](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md) over the $dK$ entries. Every column of $W\in\mathcal W_0$ is a probability vector, so this bounds $\langle W,\hat Z_t-Z_{W_t}\rangle$ for all $W\in\mathcal W_0$ together. Count the last evaluation, after which the algorithm stops, in the union bound over the iterations.
- *Volume argument* (Lemmas A.6 and A.7). Bound the volume of the minimum-volume ellipsoid around the intersection of a centred ellipsoid with a symmetric slab; Lemma A.6 attributes this bound to Jiang et al. (2017). Measure volumes in the affine space of matrices with unit column sums, in which $\mathcal W_0$ lies, not among all $K\times d$ matrices. Show that a neighbourhood of $W^\ast$ in $\mathcal W_0$ survives every cut. That an enclosing ellipsoid contains a ball around $W^\ast$ does not show this, and with the estimation errors that Lemma A.7 allows, $W^\ast$ can lie on the boundary of a cut.
- *Number of iterations.* Can the $T$ printed in Theorem 4.1 suffice? Otherwise enlarge it in both sample sizes.

The linked algorithm assumes the reward bound for every initial state. This matters when comparing it with a formulation that fixes only an initial law. In the proceedings supplement (Lemma A.3 and the proof of Lemma A.9), the vectors of base-model continuation values $\mathbb E_{M_k}[r_h+V_{W,h+1}(s_{h+1})\mid s_h,a_h]$ are taken in $[0,1]^K$ at states visited by $M^\ast$. A reward bound only from a common initial law $P_1$ need not control these values at states that no $M(W)$ reaches from $P_1$. Since the initial law is common, $M^\ast$ can visit such a state only at a stage $h\ge2$, and there the values can be as large as $H-h+1$, so at most $H-1$. The value $H-1$ occurs: in all base models let the initial state be absorbing with reward $0$ and a second state absorbing with reward $1$ in every step, and let $M^\ast$ pay $0$ and move to the second state in its first step. Check the bound at each stage, not just from $P_1$; increasing the iteration budget cannot substitute for that check.

The iteration counts also differ. The supplement’s union bound in §A.2 uses the count printed in Theorem 4.1 and (26). The volume comparison just before (26) instead gives an upper bound $dK\log(2\sqrt{2}\,d\sqrt K H/\varepsilon)/\log(5/3)$, with an extra factor $d$ inside the logarithm. Lemma A.7 prints $dK\log(2d\sqrt K H/\varepsilon)/\log(5/3)$. These are not the choice of $T$ made above.

## Remarks

The source's claims beyond the statement above. Theorem 4.1 has the same sample sizes with $T=dK\log(2\sqrt{2K}H/\varepsilon)/\log(5/3)$ as the bound for the number of iterations (not read; unverified).

*Open question: the guarantee under a reward bound from the initial law only.* Assume for $M^\ast$ and for every $M(W)$ only that the total reward from the common initial law $P_1$ is in $[0,1]$ almost surely for every policy. Do not assume that $\mathcal S$ and $\mathcal A$ are finite; assume instead that step 1 has a maximizer whenever the version space is nonempty, and that optimal policies $\pi_W$ and their value functions are available. Use the $T$ of Theorem 4.1 in both sample sizes, and in every batch new trajectories that are independent given the past. With probability at least $1-\delta$, does the algorithm stop within

$$
\widetilde O\Bigl(\frac{d^3K^2H^2}{\varepsilon^2}\,\log\frac{dKH}{\delta}\Bigr)
$$

trajectories in $M^\ast$ and return a policy $\pi$ with $v^\pi\ge v^\ast-\varepsilon-(3\sqrt{dK}+2)H\theta$? Here $\widetilde O$ leaves out further logarithmic factors, and the optimization in step 1 is not counted. The theorem above does not answer this: it assumes finite spaces and the reward bound from every initial state, and it uses a larger $T$.

- For [Partition features of a linear combination of base models](../partition-feature.md) with $d$ cells, Modi et al., Corollary 4.2, report the trajectory bound of their Theorem 4.1.
- For [Global convex combinations as linear combinations of base models](../image-combined-law-single.md), $d=1$ and $\phi\equiv 1$. Modi et al., Corollary 4.3, give a trajectory bound of $\widetilde O((K^2H^2/\varepsilon^2)\log(KH/\delta))$.
- Both are claims about the source’s version of the result and depend on the checks above.
- Modi et al., §4, discussion after Assumption 4.4, describe bilinear, nonconvex constraints in optimistic planning even for finite state and action spaces.

## Related topics

- [Episodic MDP with total reward in the unit interval](../is-normalized-episodic-mdp.md)
- [Parameter set of a linear combination of base models](../combination-params.md)
- [Linear combination of base models with feature-dependent weights](linear-combination-of-base-models.md)
- [Approximation error of a linear combination of base models](../combination-error.md)
- [Approximation error of a linear combination of base models is attained](../exists-is-min-on-combination-objective.md)
- [Zero approximation error of a linear combination of base models is realizability](../combination-error-eq-zero-iff.md)

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://proceedings.mlr.press/v108/modi20a/modi20a.pdf), AISTATS 2020, PMLR 108, §2, Examples 2.2 and 2.3, (1) and (2); §4, Algorithm 1, Theorem 4.1 (14), Corollaries 4.2 and 4.3 (15), (16), and Assumption 4.4 with its discussion. See also [the proceedings supplement](https://proceedings.mlr.press/v108/modi20a/modi20a-supp.pdf), Appendix A, especially the stopping case in the proof of Lemma A.5 and the union bound in §A.2.
- N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, [*Contextual Decision Processes with low Bellman rank are PAC-Learnable*](https://proceedings.mlr.press/v70/jiang17c/jiang17c-supp.pdf), ICML 2017, PMLR 70, proceedings supplement, §D.2, Lemma 11, (29) and Fact 4, for the ellipsoid cut in Lemma A.6 of Modi et al.
- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Theorem 4.1 and Corollaries 4.2–4.3 (not read; unverified), for the theorem.
- The form given here, with its value of $T$, and its proof are derived here.
