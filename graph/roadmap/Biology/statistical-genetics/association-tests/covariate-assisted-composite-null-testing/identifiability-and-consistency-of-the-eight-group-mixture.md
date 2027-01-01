# Identifiability and consistency of the eight-group replicability mixture

**Parameters.** Let $S=\{0,1\}^3$, and let $\mathcal G$ be the set of non-increasing functions $f:(0,1)\to[0,\infty)$ with $\int_0^1f=1$. Let $\Omega$ be the set of all $\Xi=\bigl((\xi_{klr})_{(k,l,r)\in S},f_{11},f_{21},f_{31}\bigr)$ with weights $\xi_{klr}\ge0$ of sum $1$ and $f_{11},f_{21},f_{31}\in\mathcal G$. With $f_{10}=f_{20}=f_{30}=1$ on $(0,1)$, the model density at $(x,y,z)\in(0,1)^3$ is

$$f_\Xi(x,y,z)=\sum_{(k,l,r)\in S}\xi_{klr}f_{1k}(x)f_{2l}(y)f_{3r}(z).$$

It is the joint density of the two primary p-values and the covariate of one feature in the model of [Covariate-assisted local FDR for replicability](covariate-assisted-replicability-lfdr.md). The total weight of the states whose $j$-th coordinate is $1$ is

$$w_1=\sum_{l,r}\xi_{1lr},\qquad w_2=\sum_{k,r}\xi_{k1r},\qquad w_3=\sum_{k,l}\xi_{kl1}.$$

The parameter $\Xi$ is said to satisfy (C1) if $f_{j1}(x)\to0$ as $x\to1$ for $j=1,2,3$.

**Theorem 1 (identifiability).** Let $\Xi,\Xi^*\in\Omega$ both satisfy (C1), and let $f_\Xi=f_{\Xi^*}$ almost everywhere on $(0,1)^3$. Then $\xi_{klr}=\xi^*_{klr}$ for all $(k,l,r)\in S$, and $f_{j1}=f^*_{j1}$ almost everywhere on $(0,1)$ for every $j\in\{1,2,3\}$ with $w_j>0$. If $w_j=0$, then $f_\Xi$ does not depend on $f_{j1}$, so $f_\Xi$ does not determine this function.

**Distances.** For $\Xi,\Xi^*\in\Omega$ put

$$\tau(\Xi,\Xi^*)=\sum_{(k,l,r)\in S}|\xi_{klr}-\xi^*_{klr}|+\sum_{j=1}^3\int_0^1|f_{j1}-f^*_{j1}|,\qquad h(f_\Xi,f_{\Xi^*})=\Bigl(\tfrac12\int_{(0,1)^3}\bigl(f_\Xi^{1/2}-f_{\Xi^*}^{1/2}\bigr)^2\Bigr)^{1/2}.$$

Here $\tau(\Xi,\Xi^*)=0$ means that the weights are equal and the functions are equal almost everywhere. The second is the [Hellinger distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md) between the two model distributions.

**Theorem 2 (consistency under a common envelope).** Let $F:(0,1)\to[0,\infty)$ be measurable with $\int_0^1F<\infty$ and $F(x)\to0$ as $x\to1$, and let $0<c\le1$. Let $\Omega_{F,c}$ be the set of all $\Xi\in\Omega$ with $\xi_{000}\ge c$ and $f_{j1}(x)\le F(x)$ for all $x\in(0,1)$ and $j=1,2,3$. Let $\Xi_0\in\Omega_{F,c}$ have $w_1,w_2,w_3>0$, and let $T_1,T_2,\dots$ be independent random points of $(0,1)^3$ with density $f_{\Xi_0}$. Then:

1. For every $m\ge1$ and all values of $T_1,\dots,T_m$, the likelihood $\Xi\mapsto\prod_{i=1}^mf_\Xi(T_i)$ attains its maximum over $\Omega_{F,c}$.
2. There is an event of probability $1$ on which every sequence $(\hat\Xi_m)_{m\ge1}$, with $\hat\Xi_m$ a maximiser of this likelihood over $\Omega_{F,c}$ for each $m$, satisfies $\tau(\hat\Xi_m,\Xi_0)\to0$ and $h(f_{\hat\Xi_m},f_{\Xi_0})\to0$ as $m\to\infty$.
3. This part does not need the conditions that $F(x)\to0$ as $x\to1$ and that $w_1,w_2,w_3>0$. Let $\Xi_0\in K\subseteq\Omega_{F,c}$, and suppose that every $\Xi\in\Omega_{F,c}$ that is a limit for $\tau$ of a sequence in $K$ and has $f_\Xi=f_{\Xi_0}$ almost everywhere satisfies (C1). If $F(x)\to0$ as $x\to1$, every such set $K$ has this property. Then there is an event of probability $1$ on which the following holds for every choice of maximisers $\hat\Xi_m$ of the likelihood over $K$, as $m\to\infty$ through the $m$ for which a maximiser exists: $h(f_{\hat\Xi_m},f_{\Xi_0})\to0$, the weights of $\hat\Xi_m$ converge to those of $\Xi_0$, and for every $j$ with $w_j>0$ for $\Xi_0$ the function $f_{j1}$ of $\hat\Xi_m$ converges in $L^1(0,1)$ to that of $\Xi_0$.

**Theorem 3 (false discovery rate; derived here).** Let $F$, $c$, $\Omega_{F,c}$, $\Xi_0$ and $K$ be as in part 3 of Theorem 2, and suppose that for every $m\ge1$ and all values of $T_1,\dots,T_m$ the likelihood has a maximiser over $K$; for example, let $F(x)\to0$ as $x\to1$ and $K=\Omega_{F,c}$. Let the pairs $(\sigma_i,T_i)$, $i=1,2,\dots$, of a hidden state $\sigma_i\in S$ and a point $T_i\in(0,1)^3$ be independent, each with the law of the model with parameter $\Xi_0$: the state is $s$ with the weight $\xi_s$ of $\Xi_0$ as probability, and, given the state $s$, the point has the density $f_{1s_1}(x)f_{2s_2}(y)f_{3s_3}(z)$ with the functions of $\Xi_0$. The composite null hypothesis of feature $i$ is true when the first two coordinates of $\sigma_i$ are not both $1$. For $\Xi\in\Omega_{F,c}$ the [covariate-assisted local false discovery rate](covariate-assisted-replicability-lfdr.md) is

$$\mathrm{Lfdr}_\Xi(x,y,z)=\frac1{f_\Xi(x,y,z)}\sum_{(k,l,r)\in S,\ (k,l)\ne(1,1)}\xi_{klr}f_{1k}(x)f_{2l}(y)f_{3r}(z).$$

Put $\mathrm{Lfdr}_i=\mathrm{Lfdr}_{\Xi_0}(T_i)$, let $\alpha\in(0,1)$, and suppose:

- (C4) There are continuous functions $B_1,B_2$ on $(0,1)$ such that, for every $\lambda\in(0,1)$, $\frac1m\sum_{i=1}^m\mathbf 1\{\mathrm{Lfdr}_i\le\lambda\}\to B_1(\lambda)$ and $\frac1m\sum_{i=1}^m\mathrm{Lfdr}_i\,\mathbf 1\{\mathrm{Lfdr}_i\le\lambda\}\to B_2(\lambda)$ in probability as $m\to\infty$.
- (C5) Some $\lambda_0\in(0,1)$ has $B_1(\lambda_0)>0$ and $B_2(\lambda_0)/B_1(\lambda_0)\le\alpha$.

For each $m$ let $\hat\Xi_m$ be a maximiser of the likelihood over $K$, chosen so that the values $\widehat{\mathrm{Lfdr}}_i=\mathrm{Lfdr}_{\hat\Xi_m}(T_i)$, $i\le m$, are measurable functions of $(T_1,\dots,T_m)$. Reject the $k$ features with the smallest values $\widehat{\mathrm{Lfdr}}_i$, ties ordered by index, where $k$ is the largest number in $\{1,\dots,m\}$ for which the mean of these $k$ values is at most $\alpha$; reject nothing if there is no such $k$. Let $R$ be the number of rejected features and $V$ the number of those whose composite null hypothesis is true. Then

$$\limsup_{m\to\infty}\mathbb E\left[\frac{V}{\max(R,1)}\right]\le\alpha.$$

Here $w_3$ may be $0$. Condition (C5) implies $w_1,w_2>0$: if $\xi_{110}=\xi_{111}=0$ for $\Xi_0$, then $\mathrm{Lfdr}_i=1$ for all $i$ and $B_1=0$.

## Expansion

**Proof of Theorem 1.** Write the states as $s=(s_1,s_2,s_3)$. For $A\subseteq\{1,2,3\}$ let $\pi_A$ be the sum of the $\xi_s$ over the $s\in S$ with $s_j=0$ for all $j\in A$, so that $\pi_\varnothing=1$. For $A\ne\varnothing$ integrate $f_\Xi$ over the coordinates outside $A$. As every $f_{jk}$ has integral $1$, this gives the marginal density

$$g_A(x_A)=\sum_{s\in S}\xi_s\prod_{j\in A}f_{js_j}(x_j),\qquad x_A=(x_j)_{j\in A}\in(0,1)^A,$$

and by (C1) it tends to $\pi_A$ when all $x_j$, $j\in A$, tend to $1$. By Fubini's theorem the marginal densities of $\Xi$ and $\Xi^*$ agree almost everywhere on $(0,1)^A$, hence along a sequence of points that tends to $(1,\dots,1)$, so $\pi_A=\pi^*_A$. These numbers determine the weights by inclusion and exclusion: if $Z=\{j:s_j=0\}$, then $\xi_s=\sum_{A\supseteq Z}(-1)^{|A\setminus Z|}\pi_A$. So the weights agree, and with them the $w_j$. For $A=\{j\}$ the marginal density is $1-w_j+w_jf_{j1}$, so $f_{j1}=f^*_{j1}$ almost everywhere if $w_j>0$.

Condition (C1) cannot be dropped. With $f_{11}(x)=2(1-x)$ and $\xi_{000}=\xi_{100}=\tfrac12$ the model density is $\tfrac32-x$, and so it is with $f_{11}(x)=\tfrac32-x$ and $\xi_{100}=1$. Both functions are in $\mathcal G$, but the second tends to $\tfrac12$ as $x\to1$.

**Proof of Theorem 2.**

*Compactness.* Every sequence in $\Omega_{F,c}$ has a subsequence along which the weights converge and the three functions $f_{j1}$ converge at every point of $(0,1)$. For the functions this is Helly's selection theorem: each $f\in\mathcal G$ has $xf(x)\le\int_0^xf\le1$, so the theorem applies on $[\tfrac1n,1)$ to the right-continuous versions of $1-f/n$, extended by $0$ to the left of $\tfrac1n$ and by $1$ on $[1,\infty)$, for $n\ge2$; diagonal sequences then take care of all $n$ and of the countably many points at which convergence is still open. The limit functions are non-increasing and at most $F$. By dominated convergence with the bound $F$ they have integral $1$, and the convergence also holds in $L^1(0,1)$. So the limit lies in $\Omega_{F,c}$, and $\Omega_{F,c}$ is compact for $\tau$. For given $T_1,\dots,T_m$ the likelihood is at most $\prod_{i=1}^m\sup_{\Xi\in\Omega_{F,c}}f_\Xi(T_i)<\infty$ and converges along such a subsequence. Applied to a sequence whose likelihoods tend to the supremum, this gives part 1.

*A bound near a parameter.* Fix $\Xi\in\Omega_{F,c}$ and $0<r\le1$. If $f'\in\mathcal G$, $f'\le F$ and $\int_0^1|f'-f_{j1}|<r$, then monotonicity gives, for $\sqrt r<x<1$,

$$f'(x)\le\frac1{\sqrt r}\int_{x-\sqrt r}^xf'\le\frac1{\sqrt r}\int_{x-\sqrt r}^xf_{j1}+\sqrt r.$$

Let $q_{j1}^r(x)$ be the minimum of $F(x)$ and the right-hand side for $\sqrt r<x<1$, let $q_{j1}^r(x)=F(x)$ for $0<x\le\sqrt r$, and let $q_{j0}^r=1$. Put $U_r(x_1,x_2,x_3)=\sum_{s\in S}(\xi_s+r)\prod_{j=1}^3q_{js_j}^r(x_j)$. Then $U_r$ is measurable, and $f_{\Xi'}\le U_r$ on $(0,1)^3$ for every $\Xi'\in\Omega_{F,c}$ with $\tau(\Xi',\Xi)<r$. Moreover $U_r\le9H$ with $H(x_1,x_2,x_3)=\prod_{j=1}^3\max(1,F(x_j))$, which is integrable. As $r\to0$, $U_r\to f_\Xi$ at every point whose coordinates are points of continuity of $f_{11}$, $f_{21}$ and $f_{31}$ respectively, hence almost everywhere.

*Wald's argument.* Write $f_0=f_{\Xi_0}$ and $\mathbb E$ for the expectation of a function of $T_1$. Since $f_0\ge c>0$, all quotients below are defined, and $\mathbb E[H/f_0]=\int H<\infty$. Let $\Xi\in\Omega_{F,c}$ with $\tau(\Xi,\Xi_0)>0$. All elements of $\Omega_{F,c}$ satisfy (C1), so by Theorem 1, with $w_1,w_2,w_3>0$ for $\Xi_0$, the densities $f_\Xi$ and $f_0$ differ on a set of positive measure. From $\log t\le t-1$, with equality only for $t=1$, it follows that $\mathbb E\log(f_\Xi/f_0)<\int f_\Xi-1=0$, where the value $-\infty$ is allowed. Since $\log(U_r/f_0)\le9H/f_0$, Fatou's lemma gives $\limsup_{r\to0}\mathbb E\log(U_r/f_0)\le\mathbb E\log(f_\Xi/f_0)<0$. So, by monotone convergence as $M\to\infty$, there are $r>0$ and $M>0$ for which $u=\max(\log(U_r/f_0),-M)$ is integrable with $\mathbb E u<0$.

Let $\varepsilon>0$. The set of all $\Xi\in\Omega_{F,c}$ with $\tau(\Xi,\Xi_0)\ge\varepsilon$ is compact, so finitely many of the balls $\tau(\cdot,\Xi)<r$ found in this way cover it. By the strong law of large numbers, almost surely for all large $m$ the sum $\sum_{i=1}^mu(T_i)$ is negative for each of the finitely many functions $u$. Then $\prod_{i=1}^mf_\Xi(T_i)<\prod_{i=1}^mf_0(T_i)$ for all $\Xi$ in this set, and no maximiser lies in it. With $\varepsilon=1,\tfrac12,\tfrac13,\dots$ this gives an event of probability $1$ on which $\tau(\hat\Xi_m,\Xi_0)\to0$. The last claim follows from $h(f_\Xi,f_{\Xi^*})^2\le\tfrac12\int|f_\Xi-f_{\Xi^*}|\le\tfrac12\tau(\Xi,\Xi^*)$.

*Part 3.* The compactness of $\Omega_{F,c}$ and the bound near a parameter do not use that $F(x)\to0$. Let $\varepsilon>0$. Since $h(f_\Xi,f_{\Xi^*})^2\le\tfrac12\tau(\Xi,\Xi^*)$, the set of all $\Xi\in\Omega_{F,c}$ with $h(f_\Xi,f_{\Xi_0})\ge\varepsilon$ is compact, and on it $f_\Xi$ and $f_{\Xi_0}$ differ on a set of positive measure. So Wald's argument applies to this set, without Theorem 1, and the comparison is with $\Xi_0\in K$. This gives $h(f_{\hat\Xi_m},f_{\Xi_0})\to0$ almost surely. By compactness every subsequence of the $\hat\Xi_m$ has a further subsequence that converges for $\tau$ to some $\Xi\in\Omega_{F,c}$. Then $f_\Xi=f_{\Xi_0}$ almost everywhere, and $\Xi$ and $\Xi_0$ satisfy (C1) by the hypothesis on $K$. So Theorem 1 gives the same weights and, for $w_j>0$, the same function $f_{j1}$ almost everywhere.

**Reason for Theorem 3.** By part 3 of Theorem 2 the weights converge, and by monotonicity the fitted functions $f_{j1}$ with $w_j>0$ converge at every point of continuity of the true ones. A state of weight $0$ under $\Xi_0$ contributes to the fitted density at $T_i$ at most its fitted weight, which tends to $0$, times $\prod_{j=1}^3\max(1,F(T_{ij}))$, where $T_{ij}$ is the $j$-th coordinate of $T_i$. All model densities are at least $c$. This gives that the mean over $i\le m$ of $|\widehat{\mathrm{Lfdr}}_i-\mathrm{Lfdr}_i|$ tends to $0$ almost surely. By (C4) and (C5) there is a $\delta>0$ with $R\ge\delta m$ with probability tending to $1$. The rejected features are determined by $T_1,\dots,T_m$ in a measurable way. Given all $T_i$, the composite null hypotheses are true independently with the probabilities $\mathrm{Lfdr}_i$, so $V$ differs from the sum of the $\mathrm{Lfdr}_i$ of the rejected features by $o(m)$ in probability, and this sum is at most $\alpha R+o(m)$.

**The source's claims beyond the statements above.** The source states Theorem 1 with $f_{j1}=f^*_{j1}$ almost everywhere for all $j=1,2,3$, without the condition $w_j>0$; for $w_j=0$ this fails, as noted there. The source states consistency, $\tau(\hat\Xi_m,\Xi_0)\to0$ in probability, for the maximum-likelihood estimator under (C1) and the following condition.

- (C2) There are a function $F>0$ on $(0,1)$ and constants $C,c>0$ with $\int_0^1F<\infty$ and $\int_0^1F^2<C$, such that every parameter $\Xi$ has $f_{11},f_{21},f_{31}<F$ and $\xi_{000}\ge c$.

This condition cannot hold for every $\Xi\in\Omega$, since $\Omega$ contains parameters with $\xi_{000}=0$; it has to be read as a condition on a smaller set of parameters, over which the likelihood is maximised. It does not make $F$ tend to $0$ at $1$, and then (C1) can be lost in a limit: functions in $\mathcal G$ that tend to $0$ only very close to $1$ can converge in $L^1(0,1)$ to one that does not tend to $0$.

*Example.* Let $\Lambda$ be the set of all $\Xi\in\Omega$ that satisfy (C1), $\xi_{000}\ge\tfrac1{100}$ and $f_{11},f_{21},f_{31}\le3$. All its elements satisfy (C1), and (C2) holds for $\Lambda$ with the constant function $F=4$, $C=17$ and $c=\tfrac1{100}$. Let $\Xi_0\in\Lambda$ have all weights $\tfrac18$ and $f_{j1}(x)=2(1-x)$ for $j=1,2,3$. Then for all $m\ge1$ and all points $T_1,\dots,T_m$ of $(0,1)^3$, no maximiser of the likelihood over $\Lambda$ lies at distance $\tau$ less than $\tfrac1{20}$ from $\Xi_0$. To see this, let $\Xi\in\Lambda$ with $\tau(\Xi,\Xi_0)<\tfrac1{20}$. For $l,r\in\{0,1\}$ put $\xi'_{1lr}=\tfrac43\xi_{1lr}$ and $\xi'_{0lr}=\xi_{0lr}-\tfrac13\xi_{1lr}\ge\tfrac1{60}$, and put $f'=\tfrac34f_{11}+\tfrac14\le\tfrac52$. Then $\xi'_{0lr}+\xi'_{1lr}f'=\xi_{0lr}+\xi_{1lr}f_{11}$, so the model density is unchanged, but $f'$ does not tend to $0$ at $1$. Choose $0<\delta\le\tfrac1{15}$ such that the first coordinates of $T_1,\dots,T_m$ are less than $1-\delta$, and let $f''$ be $f'/\int_0^{1-\delta}f'$ on $(0,1-\delta)$ and $0$ on $[1-\delta,1)$. Since $\tfrac14\le f'\le\tfrac52$, the integral lies in $[\tfrac56,1)$. Hence $f''\in\mathcal G$, $f''\le3$, and $f''>f'$ at these coordinates. So the parameter with the weights $\xi'$ and with $f''$ in place of $f_{11}$ lies in $\Lambda$ and, since $\xi'_{100}>0$, has a larger likelihood than $\Xi$.

Maximisers over $\Lambda$ do exist. If (C1) is dropped, there is one by the compactness argument above, with the constant $3$ as bound. Each of its functions $f=f_{j1}$ can be replaced by the function $\min(3,\lambda f)$ on $(0,1-\delta)$ and $0$ on $[1-\delta,1)$, where $0<\delta<\tfrac23$, all coordinates of the $T_i$ are less than $1-\delta$, and $\lambda\ge1$ is chosen such that the integral is $1$. If $f=0$ on $[1-\delta,1)$, then $\lambda=1$ has this property; otherwise $f>0$ on $(0,1-\delta)$, and there is such a $\lambda$ because $3(1-\delta)>1$. This does not lower the likelihood, and the new parameter lies in $\Lambda$. So maximum-likelihood estimation over $\Lambda$ is not consistent at $\Xi_0$.

The source computes the estimator by the EM algorithm over the hidden states. In the M-step each function $f_{j1}$ is updated by a weighted non-increasing fit, obtained by the pool-adjacent-violators algorithm, which keeps the iterates in $\mathcal G$. If the total weight in this fit is $0$, the current function can be kept. Theorem 2 is about maximisers over $\Omega_{F,c}$, or over a subset $K$, and does not say that these iterates approach a maximiser.

The source also states that, for a level $\alpha\in(0,1)$, the step-up procedure on the local false discovery rates computed with $\hat\Xi_m$ in place of $\Xi_0$ controls the false discovery rate of the composite replicability nulls asymptotically at level $\alpha$. Its conditions are (C1), (C2), the conditions (C4) and (C5) of Theorem 3, and the following.

- (C3) $f_{11},f_{21},f_{31}\in\mathcal G$.

The argument has two steps: the estimated local false discovery rates converge to those at $\Xi_0$, and the step-up rule with the latter controls the false discovery rate. It rests on consistency, which by the example does not follow from (C1) and (C2) alone. With (C2) read as a condition on the set over which the likelihood is maximised, the claim is false in general; Theorem 3 gives a case in which it holds.

## Remarks

**Two components without a shape restriction.** Without a shape restriction on the non-null density the family of the two-component mixtures $(1-w)+wf$ of the uniform density and a density $f$ on $(0,1)$, with $0\le w\le1$, is not identifiable, since part of the non-null density can be traded for uniform mass (derived here). Let $0<w<w'\le1$ and $f'=\bigl((w'-w)+wf\bigr)/w'$. Then $f'\ge0$, $\int_0^1f'=1$ and $(1-w')+w'f'=(1-w)+wf$.

**Hellinger consistency.** In part 3 of Theorem 2 the convergence $h(f_{\hat\Xi_m},f_{\Xi_0})\to0$ also holds without the hypothesis on the limits of sequences in $K$ (derived here). So it holds for every set $K$ with $\Xi_0\in K\subseteq\Omega_{F,c}$, also where the weights and the functions do not converge. The reason is that the proof uses this hypothesis only after the convergence in Hellinger distance is shown.

## Depends on

- [Covariate-assisted local FDR for replicability](covariate-assisted-replicability-lfdr.md)
- [Hellinger distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Proof depends on

- [Almost everywhere equality on a product passes to almost every section](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/almost-everywhere-equality-on-sections.md)
- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Sources

- Y. Li, Y. Li, H. Ma, Z. Yue, X. Zhang, "Coconut: covariate-assisted composite null hypothesis testing with applications to replicability analysis of high-throughput experimental data", *BMC Bioinformatics* 26 (2025), Methods: estimation of the unknowns (EM with PAVA), Theorem 1, Theorem 2 and Theorem 3 with conditions (C1)–(C5), <https://doi.org/10.1186/s12859-025-06163-8>, PMCID PMC12210505.
- derived here: Theorem 1 with the condition $w_j>0$, Theorems 2 and 3 in the forms in which they stand here, and the two remarks.
