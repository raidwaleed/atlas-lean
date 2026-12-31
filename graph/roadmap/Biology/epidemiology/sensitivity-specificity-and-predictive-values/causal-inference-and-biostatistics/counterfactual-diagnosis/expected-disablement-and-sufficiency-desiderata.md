# Expected disablement and sufficiency desiderata

This page asks whether two counterfactual measures for ranking the diseases that may explain a patient's symptoms, the expected disablement and the expected sufficiency, meet three minimal desiderata for any such diagnostic measure.

**Setting.** A finite three-layer diagnostic Bayesian network has binary risk factors, diseases and symptoms, read as a structural causal model with finite-valued, mutually independent node disturbances. Arrows run from risk factors to diseases and from diseases to symptoms. The disease layer also contains an always-on, parentless background node: it is a parent of every symptom, supplies the leak, and is not a candidate disease. Each symptom is a **noisy-OR** of its parents: it is on exactly when at least one active parent transmits to it. For each symptom $s$, the transmission failures of its parents $i$ are mutually independent, with failure probabilities $\lambda_{i,s}\in[0,1]$.

Evidence $\mathcal E$ of positive probability fixes the values of the queried symptoms $O$, with $S_+$ present and $S_-$ absent. A counterfactual state $S'$ ranges over all binary assignments on $O$, and $S'_+$ is its set of present symptoms (this page's formal reading). The probability $P(S'\mid\mathcal E,\mathrm{do}(X=x))$ uses the same disturbances for the factual patient and for the patient under the intervention setting $X$ to $x$. The posterior probability of disease $D$ is $P(D=1\mid\mathcal E)$.

**Definitions.** The **expected disablement** of disease $D$ is the expected number of present symptoms that would switch off if $D$ were cured,

$$E_{\mathrm{dis}}(D,\mathcal E)=\sum_{S'}|S_+\setminus S'_+|\,P(S'\mid\mathcal E,\mathrm{do}(D=0)).$$

Its **expected sufficiency** is the expected number of present symptoms that would persist if all other direct causes of the present symptoms were switched off,

$$E_{\mathrm{suff}}(D,\mathcal E)=\sum_{S'}|S'_+|\,P\bigl(S'\mid\mathcal E,\mathrm{do}(\mathrm{Pa}(S_+)\setminus\{D\}=0)\bigr).$$

Here $\mathrm{Pa}(S_+)$ is the union of the parent sets of the present symptoms, including the background parent whenever $S_+$ is nonempty.

**Theorem.** For each $s\in S_+$, let $A_s$ be the set of its active parents that transmitted to it in the factual patient. For disablement, the event that $D$ explains $s$ is $H_{D,s}=\{A_s=\{D\}\}$; for sufficiency it is $H_{D,s}=\{D\in A_s\}$. Each measure $M$ satisfies the following three desiderata with its respective explanation event.

(i) **Consistency.** The measure is proportional to the posterior probability of the disease:

$$M(D,\mathcal E)=P(D=1\mid\mathcal E)\sum_{s\in S_+}P(H_{D,s}\mid\mathcal E,D=1).$$

The conditional explanation probabilities in this factor are taken as zero when $P(\mathcal E,D=1)=0$ (a convention).

(ii) **Causality.** If, for every present symptom $s$, the edge from $D$ to $s$ is absent or has $\lambda_{D,s}=1$, then $M(D,\mathcal E)=0$.

(iii) **Simplicity.** One disease ranks strictly above another exactly when it explains more of the present symptoms in expectation: $M(D_1,\mathcal E)>M(D_2,\mathcal E)$ if and only if

$$\sum_{s\in S_+}P(H_{D_1,s}\mid\mathcal E)>\sum_{s\in S_+}P(H_{D_2,s}\mid\mathcal E).$$

## Depends on

- [Counterfactual probability given evidence](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)

## Proof depends on

- [Counterfactual probability given evidence](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)

## Remarks

The source's claims beyond the statement above. Expected sufficiency assumes diseases are sufficient causes of their symptoms; the expected disablement is the fallback when that fails (Richens–Lee–Johri, Results, section "Counterfactual diagnosis", the discussion after Definition 2).

## Sources

- J. G. Richens, C. M. Lee, S. Johri, "Improving the accuracy of medical diagnosis with causal machine learning", Nature Communications 11 (2020), Definitions 1-2 and Theorem 1 (Results, section "Counterfactual diagnosis"), Fig. 1b (noisy-OR), the desiderata i–iii (Results, section "Principles for diagnostic reasoning"), <https://doi.org/10.1038/s41467-020-17419-7> (PMC7419549).
