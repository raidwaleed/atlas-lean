# Replicated LIS under a Cartesian hidden Markov model

**Replicability null.** Two association studies test the same $m$ SNPs. Let $H_{i,j}\in\{0,1\}$ indicate that SNP $j$ is associated in study $i=1,2$. The no-replicability null for SNP $j$ is

$$\mathcal H^{NR}_{0j}:\ (H_{1,j},H_{2,j})\in\{(0,0),(1,0),(0,1)\},$$

i.e. association in at most one study, and a discovery ($\delta_j=1$) claims association in both.

**Cartesian hidden Markov model.** The pairs $(H_{1,j},H_{2,j})_{j=1}^m$ form a stationary, irreducible, aperiodic four-state Markov chain with transitions $A_{uv}=P\bigl((H_{1,j+1},H_{2,j+1})=v\mid(H_{1,j},H_{2,j})=u\bigr)$ and initial law $\pi=(\pi_{00},\pi_{10},\pi_{01},\pi_{11})$. Given the states, the z-values $z_{i,j}=\Phi^{-1}(1-p_{i,j})$ are independent with

$$Z_{i,j}\mid H_{i,j}\sim(1-H_{i,j})f_{i0}+H_{i,j}f_{i1},$$

typically $f_{i0}=N(0,1)$ and $f_{i1}=N(\mu_i,\sigma_i^2)$.

**repLIS statistic and procedure.**

$$\mathrm{repLIS}_j=P\bigl(\mathcal H^{NR}_{0j}\text{ true}\mid\{z_{1,i}\}_{i=1}^m,\{z_{2,i}\}_{i=1}^m\bigr).$$

Order the values increasingly, $\mathrm{repLIS}_{(1)}\le\dots\le\mathrm{repLIS}_{(m)}$, equal values by increasing index of their SNPs, and reject $\mathcal H^{NR}_{0(1)},\dots,\mathcal H^{NR}_{0(l)}$, where $l$ is the largest $t\in\{1,\dots,m\}$ with $\tfrac1t\sum_{j=1}^t\mathrm{repLIS}_{(j)}\le\alpha$. Reject nothing if there is no such $t$.

**Error rates.** Consider a procedure that decides from the z-values, and possibly from random numbers that are independent of the states and the z-values, which hypotheses to reject. Let $R$ be the number of rejected hypotheses, $V$ the number of true null hypotheses among them, and $W$ the number of false null hypotheses that are not rejected. Then

$$
\mathrm{FDR}=\mathbb E\Bigl[\frac VR\Bigr],\qquad \mathrm{FNR}=\mathbb E\Bigl[\frac W{m-R}\Bigr],\qquad \mathrm{mFDR}=\frac{\mathbb E V}{\mathbb E R},\qquad \mathrm{mFNR}=\frac{\mathbb E W}{\mathbb E(m-R)},
$$

where $0/0$ is read as $0$. The last two are called the marginal rates.

**Theorem.** Let the data follow the Cartesian HMM with known parameters.

1. For every $m\ge1$ and every $\alpha\ge0$ the repLIS procedure has $\mathrm{FDR}\le\alpha$ and $\mathrm{mFDR}\le\alpha$.
2. Suppose that the parameters do not depend on $m$, and let $0\le\alpha<1-\pi_{11}$. Let $\beta_m^*$ be the infimum of the $\mathrm{mFNR}$ over all procedures with $\mathrm{mFDR}\le\alpha$. Then the $\mathrm{mFNR}$ of the repLIS procedure is $\beta_m^*+o(1)$ as $m\to\infty$.

**Computation.** Let the forward variable $\alpha_j(p,q)$ be the joint density of the z-values of the SNPs $1,\dots,j$ and the state $(H_{1,j},H_{2,j})=(p,q)$, and let the backward variable $\beta_j(p,q)$ be the conditional density of the z-values of the SNPs $j+1,\dots,m$ given $(H_{1,j},H_{2,j})=(p,q)$, both at the observed values. Then $\alpha_1(p,q)=\pi_{pq}f_{1p}(z_{1,1})f_{2q}(z_{2,1})$ and $\beta_m(p,q)=1$, and, where the density of all z-values is positive,

$$\mathrm{repLIS}_j=1-\frac{\alpha_j(1,1)\beta_j(1,1)}{\sum_{p,q\in\{0,1\}}\alpha_j(p,q)\beta_j(p,q)},$$

$$\alpha_{j+1}(p,q)=\sum_{s,t}\alpha_j(s,t)\,A_{(s,t)(p,q)}\,f_{1p}(z_{1,j+1})f_{2q}(z_{2,j+1}),\quad \beta_j(p,q)=\sum_{s,t}A_{(p,q)(s,t)}\,f_{1s}(z_{1,j+1})f_{2t}(z_{2,j+1})\,\beta_{j+1}(s,t).$$

In practice the parameters are replaced by EM estimates (plug-in repLIS).

## Remarks

The source states that the $\mathrm{FNR}$ of the repLIS procedure is $\beta_m^{**}+o(1)$, where $\beta_m^{**}$ is the infimum of the $\mathrm{FNR}$ over all procedures with $\mathrm{FDR}\le\alpha$. This is not so for every model and every level.

Derived here: it is so in the following two cases.

- For $\alpha=0$ it is equal to $\beta_m^{**}$ for every $m$. A procedure with $\mathrm{FDR}=0$ almost surely rejects only hypotheses with $\mathrm{repLIS}_j=0$, which are false given the z-values. The repLIS procedure rejects all of these, and a further rejection of this kind never increases the expected proportion, given the z-values, of false hypotheses among those not rejected.
- For $\alpha>1-\pi_{11}$, and parameters that do not depend on $m$, it tends to $0$, and $\beta_m^{**}=0$. The mean of the values $\mathrm{repLIS}_1,\dots,\mathrm{repLIS}_m$ converges to $1-\pi_{11}$ in probability, so the probability that all hypotheses are rejected tends to $1$. The procedure that always rejects everything has $\mathrm{FDR}=1-\pi_{11}$ and $\mathrm{FNR}=0$.

At the level $\alpha=1-\pi_{11}$ the optimality for the $\mathrm{FNR}$ and an extension of part 2 of the theorem to this level can fail.

## Expansion

Write $T_j=\mathrm{repLIS}_j$ and $\mu=1-\pi_{11}$, and let $S$ be the sum of the values $T_j$ of the rejected hypotheses.

**Part 1.** Given the z-values, the null hypothesis of SNP $j$ is true with probability $T_j$. So the bound on the $\mathrm{FDR}$ is the theorem that [the sorted-prefix rejection set controls the false discovery rate](../../../../Probability/hypothesis-testing/multiple-testing/sorted-prefix-rejection/integral-false-discovery-proportion-sort.md). By the choice of $l$ one has $S\le\alpha R$ for all z-values, and taking expectations gives $\mathbb EV=\mathbb ES\le\alpha\,\mathbb ER$.

**Part 2.** In both marginal rates the truth of each null hypothesis can be replaced by the value $T_j$. Among the procedures with a given expected fraction of rejections, rejecting the smallest values makes both marginal rates smallest. Let $\kappa$ be the conditional probability, given all z-values of the stationary model with SNPs $j\in\mathbb Z$, that the null hypothesis of SNP $0$ is true. The empirical law of $T_1,\dots,T_m$ and its expectation converge to the law of $\kappa$, which has mean $\mu>\alpha$. If $P(\kappa<\alpha)>0$, the largest fraction of smallest values with a mean of at most $\alpha$ depends continuously on the law there, so the rejected fraction of the repLIS procedure and the optimal fraction have the same limit, which is less than $1$, and the two values of the $\mathrm{mFNR}$ have the same limit. If $\kappa\ge\alpha$ almost surely, then all $T_j\ge\alpha$ almost surely. A procedure with $\mathrm{mFDR}\le\alpha$ then almost surely rejects only hypotheses with $T_j=\alpha$, and the repLIS procedure rejects all of them, so its $\mathrm{mFNR}$ is $\beta_m^*$.

**Comparison of the two false discovery rates.** Let the parameters not depend on $m$. Then for every $\alpha\ge0$ the $\mathrm{FDR}$ and the $\mathrm{mFDR}$ of the repLIS procedure agree up to $O(1/\sqrt m)$ as $m\to\infty$. Since the chain mixes geometrically, the number of true null hypotheses has variance $O(m)$. The sum $\sum_jT_j$ is its conditional expectation given the z-values, so it has variance $O(m)$ too, and mean $\mu m$. There are three cases.

- $P(\kappa<\alpha)>0$ and $\alpha\le\mu$. All hypotheses with $T_j\le\alpha$ are rejected, and $\alpha R\ge\sum_j(\alpha-T_j)\mathbf 1_{A_j}$ for all events $A_j$ that the z-values determine. Let $A_j$ be the event that the null hypothesis of SNP $j$ has conditional probability less than $\alpha$ given the z-values within a distance $d$ of $j$. For large $d$ this sum has a mean of order $m$ and variance $O(m)$, so $R\ge cm$ for some $c>0$ up to a probability $O(1/m)$. The number $D=\alpha R-S\ge0$ is at most $1$ if $R<m$, and it is $\alpha m-\sum_jT_j$ if $R=m$. So $\mathbb ED=O(\sqrt m)$, and both rates are $\alpha+O(1/\sqrt m)$.
- $\alpha>\mu$. All hypotheses are rejected up to a probability $O(1/m)$, and both rates are $\mu+O(1/m)$.
- $\kappa\ge\alpha$ almost surely. Then all $T_j\ge\alpha$ almost surely, and only hypotheses with $T_j=\alpha$ are rejected. Either $T_j=\alpha$ has probability $0$ for all $j$ and $m$, and both rates are $0$; or for all large $m$ some $T_j$ is $\alpha$ up to a probability $O(1/m)$, and then the $\mathrm{mFDR}$ is $\alpha$ and the $\mathrm{FDR}$ is $\alpha P(R>0)=\alpha+O(1/m)$.

**Classification loss.** For $\lambda\ge0$ and the weighted loss $\frac1m\sum_j\bigl[\lambda\,\mathbf 1\{\mathcal H^{NR}_{0j}\text{ true}\}\delta_j+H_{1,j}H_{2,j}(1-\delta_j)\bigr]$ it is a Bayes rule to reject when $\lambda T_j<1-T_j$; either decision is optimal at equality. For $\lambda>0$ and $T_j<1$ this is a threshold for the odds $\Lambda_j=T_j/(1-T_j)$, which increase with $T_j$.

**Neighbouring SNPs.** The Markov chain on the product state space lets a strong signal in one study and moderate evidence at neighbouring SNPs in the other combine. The procedure can thereby find whole clusters of replicated SNPs, also SNPs in them that a ranking by single p-values would miss.

## Depends on

- [Region-specific pooled LIS procedure](region-specific-pooled-lis-procedure.md)
- [Hidden Markov model](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Proof depends on

- [The sorted-prefix rejection set controls the false discovery rate](../../../../Probability/hypothesis-testing/multiple-testing/sorted-prefix-rejection/integral-false-discovery-proportion-sort.md)
- [Forward variables of a hidden Markov model](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/forward.md)

## Sources

- P. Wang, W. Zhu, "Replicability analysis in genome-wide association studies via Cartesian hidden Markov models", *BMC Bioinformatics* 20 (2019), Equations (1)–(6), Theorem 1, and the forward–backward and EM sections of Methods, <https://doi.org/10.1186/s12859-019-2707-7>, PMCID PMC6423849.
- Derived here: part 2 of the theorem, in this form for the marginal rates, the two cases under Remarks, and the proof that the FDR and the marginal FDR agree up to $O(1/\sqrt m)$.
