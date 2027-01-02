# Identifiability of Λ-coalescents and demography from the expected SFS

**Setting.** As in [the expected SFS of a Ξ-coalescent](expected-sfs-from-first-coalescence-times-of-xi-coalescents.md): a coalescent with rates $\Xi(d\mathbf{x})/\zeta(t)$, block-counting rate matrix $\mathbf{Q}$ with $\lambda_k = -(\mathbf{Q})_{kk}$, and expected site frequency spectrum $\boldsymbol{\tau}_n$ of a sample of size $n$. A $\Lambda$-coalescent is the case where $\Xi$ charges only single mergers, with $\Lambda$ a finite measure on $[0,1]$.

**Monotonicity lemma.** For every $\Xi$, the total merger rates satisfy $\lambda_{k+1} = \lambda_k + \frac{k}{\binom{k+1}{2}}(\mathbf{Q})_{k+1,k}$, so $(\lambda_k)_{k\ge2}$ is nondecreasing, and it is strictly increasing in $k$ if and only if $\Xi \in \mathcal{X}$, the measures with $(\mathbf{Q})_{k+1,k} > 0$ for every $k \ge 2$ (a single pairwise merger has positive rate for every sample size). For a $\Lambda$-coalescent, $(\mathbf{Q})_{k+1,k} = \binom{k+1}{2}\int_{[0,1]}(1-x)^{k-1}\Lambda(dx)$, so $\Lambda \in \mathcal{X}$ if and only if $\Lambda([0,1)) > 0$, that is, $\Lambda$ is not of the form $c\,\delta_1$ with $c \ge 0$. The source states the lemma as "For all $\Xi \in \mathcal{X}$ and all $\Lambda$ other than $\Lambda(dx) = \delta_1(dx)$ (i.e., the star coalescent), the sequence $(\lambda_k)_{k \ge 2}$ is strictly increasing", and says "$\mathcal{X}$ contains all $\Lambda$ measures except for $\delta_1$". The page differs because these fail for $\Lambda = c\,\delta_1$ with $c \ne 1$ (only full mergers, so $\lambda_k = c$ for every $k$) and for $\Lambda = 0$ (all rates vanish), and the strict increase needs $\Xi \in \mathcal{X}$, which is the hypothesis the source's proof uses.

**Theorem (identifying the merger measure, constant size).**

1. Among point-mass coalescents $\{\delta_z : z \in [0,1]\}$, the expected SFS of a sample of size $n \ge 3$ determines $z$.
2. Among Beta coalescents $\{\mathrm{Beta}(2-\alpha,\alpha) : \alpha \in [1,2)\}$, the expected SFS with $n \ge 3$ determines $\alpha$.
3. Within the union of Kingman's coalescent under exponential growth $\{\delta_0/(ae^{-bt}) : a,b > 0\}$, the point-mass coalescents and the Beta coalescents above, the expected SFS with $n \ge 4$ determines the model and its parameters. In particular exponential population growth and multiple mergers, which both produce an excess of rare variants, are distinguishable from the expected SFS of four or more sequences.

**Theorem (identifying the size history).** Fix $\Xi \in \mathcal{X}$ (for $\Lambda$-coalescents: every $\Lambda$ with $\Lambda([0,1)) > 0$, see the lemma) and the mutation rate $\theta/2 > 0$. Let $\mathcal{F}$ be a family of positive continuous functions on $\mathbb{R}_{\ge 0}$, and let $\mathcal{M}_K(\mathcal{F})$ be the class of functions $\zeta$ with at most $K$ pieces from $\mathcal{F}$: there are $1 \le p \le K$, change points $0 = t_0 < t_1 < \dots < t_p = \infty$ and $f_1, \dots, f_p \in \mathcal{F}$ with $\zeta(t) = f_i(t - t_{i-1})$ on $[t_{i-1}, t_i)$. For $f$ in $\mathcal{F}$ or in $\mathcal{M}_K(\mathcal{F})$ put $R_f(t) = \int_0^t f(s)^{-1}\,ds$ and $\widetilde f(\tau) = f(R_f^{-1}(\tau))$ for $\tau \in R_f(\mathbb{R}_{\ge 0})$. The sign-change complexity $\mathcal{S}(\mathcal{F})$ is the supremum, over $f_1, f_2 \in \mathcal{F}$ and $a \ge 0$, of the number of sign changes of

$$
\tau \mapsto \widetilde f_1(\tau) - \widetilde f_2(\tau - a)
$$

on the common domain of its two terms. Sign changes are counted by alternations, as on the page on the [sign-variation bound for Laplace transforms](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sign-variation-bound-for-laplace-transforms.md): their number is the supremum of the integers $r \ge 0$ for which the function takes nonzero values of alternating signs at some points $\tau_0 < \dots < \tau_r$ of the domain, and $0$ if it has no nonzero value. Let $\psi^\Xi_n$ be the number of zero entries in the first column of $\mathbf{U}^{-1}$ in the [spectral decomposition](expected-sfs-from-first-coalescence-times-of-xi-coalescents.md) of the $n \times n$ matrix $\mathbf{Q}$. If $\mathcal{S}(\mathcal{F}) < \infty$ and $n \ge 2K + (2K-1)\mathcal{S}(\mathcal{F}) + \psi^\Xi_n$, then no two different $\zeta \in \mathcal{M}_K(\mathcal{F})$ have the same finite expected SFS $\boldsymbol{\tau}_n$. Without such a restriction $\zeta$ is not identifiable, already for Kingman's coalescent.

## Depends on

- [Expected SFS of a Ξ-coalescent from first-coalescence times](expected-sfs-from-first-coalescence-times-of-xi-coalescents.md)
- [The Beta-coalescent measure on the unit interval](../../merger-rates-and-beta-coalescents/beta-lambda.md)
- [Sign-variation bound for Laplace transforms](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sign-variation-bound-for-laplace-transforms.md), for the count of sign changes

## Remarks

The source describes $\mathcal{S}(\mathcal{F})$ only informally, by how often a difference $f_1 - f_2$ of two members changes sign, and refers to Bhaskar and Song (2014, Definition 4), who compare the members in rescaled time and with a shift, as above. The shift cannot be left out if $K \ge 2$, because the pieces of two models may start at different times. To see this, let $g$ be a nonzero continuous function on $[0,1]$ with $g(0) = g(1) = 0$, $|g| \le \tfrac12$ and $\int_0^1 g(\tau) e^{-\lambda_k \tau}\,d\tau = 0$ for $2 \le k \le n$. Such a $g$ exists, because these are finitely many linear conditions. Let $f$ be the positive continuous function with $\widetilde f = 1$ on $[0,1]$ and $\widetilde f(\tau) = 1 + g(\tau - j)$ on $[j, j+1]$ for every integer $j \ge 1$. The only difference $f_1 - f_2$ of members of $\{f\}$ is zero, so without the shift the complexity of this family would be $0$, whatever $n$ is. Let $\zeta$ follow $f$ up to the time $t_1$ with $R_f(t_1) = 1$ and then start again, $\zeta(t) = f(t - t_1)$ for $t \ge t_1$. Then $\widetilde f(\tau) - \widetilde\zeta(\tau)$ is $g(\tau - 1)$ on $[1,2]$ and $0$ elsewhere. So $f$ and $\zeta$ are different members of $\mathcal{M}_2(\{f\})$ with the same $c_{k,k}$ for $2 \le k \le n$, and hence with the same $\boldsymbol{\tau}_n$.

Bhaskar and Song count sign changes by points (their Definition 3), not by alternations. The bound on the zeros of a Laplace transform fails with that count ([sign-variation bound for Laplace transforms](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sign-variation-bound-for-laplace-transforms.md), Expansion, item 2).

The spectrum has to be finite: for Kingman's coalescent, $\zeta(t) = e^t$ and $\zeta(t) = 2e^t$ both give $\tau_{n,i} = \infty$ for every $i$, although $\mathcal{S}(\mathcal{F}) = 0$ for the family of these two functions.

For Kingman's coalescent $\lambda_k = \binom{k}{2}$ and $\psi^{\delta_0}_n = 0$. The [page on the generalized Descartes rule](../../../site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/sign-change-complexity-and-demographic-identifiability/generalized-descartes-rule-and-sign-change-complexity.md) has this case as its Theorem 6, for families that satisfy a growth condition.

## Expansion

Since $\boldsymbol{\tau}_n$ is in bijection with the expected TMRCAs, identifiability reduces to whether the TMRCA vector separates parameters. For the one-parameter families with constant size, the expected TMRCAs of samples of sizes $2$ and $3$ already separate the parameter values, while the additional growth parameter of the exponential Kingman model needs a fourth sample size.

For the size history, suppose that $\zeta_1, \zeta_2 \in \mathcal{M}_K(\mathcal{F})$ have the same finite $\boldsymbol{\tau}_n$. Then $c_{2,2} = \mathbb{E}T^{(2)}_{\mathrm{MRCA}}$ is finite for both, and so is every $c_{k,k} \le c_{2,2}$.

1. The two models have the same $\mathbf{a}_n = -(\mathbf{U}\mathbf{D})_{2:n,2:n}\,\mathbf{c}_n$. Since $\mathbf{U}$ is lower triangular with ones on the diagonal, they have the same $c_{k,k}$ for each $k \in \{2, \dots, n\}$ for which the entry of the first column of $\mathbf{U}^{-1}$ in row $k$ is not zero. These are $n - 1 - \psi^\Xi_n$ values of $k$, because the entry in row $1$ is $1$.
2. Since $c_{2,2}$ is finite, $\widetilde\zeta_1$ and $\widetilde\zeta_2$ are defined on all of $\mathbb{R}_{\ge 0}$, and the substitution $\tau = R_\zeta(t)$ turns the first-coalescence times into values of a Laplace transform:

    $$
    c_{k,k} = \int_0^\infty e^{-\lambda_k R_\zeta(t)}\,dt = \int_0^\infty \widetilde\zeta(\tau)\,e^{-\lambda_k \tau}\,d\tau .
    $$

    The integrals converge absolutely, as $\lambda_k \ge \lambda_2$. So the transform of $h = \widetilde\zeta_1 - \widetilde\zeta_2$ vanishes at $n - 1 - \psi^\Xi_n$ points of $[\lambda_2, \infty)$, which are distinct by the monotonicity lemma.
3. On each of at most $2K-1$ common pieces, $h$ is a difference of two shifted members of $\mathcal{F}$ in rescaled time. So $h$ has at most $(2K-2) + (2K-1)\mathcal{S}(\mathcal{F})$ sign changes.
4. If $h$ is not identically zero and has $r$ sign changes, its transform has at most $r$ distinct zeros in $[\lambda_2, \infty)$. For $r+1$ distinct points $x_0, \dots, x_r$ there, some nonzero linear combination of the functions $e^{-x_i \tau}$ vanishes at the $r$ places where $h$ changes sign. A nonzero combination has at most $r$ real zeros, counted with multiplicity, so it changes sign exactly there. Hence its product with $h$ has a nonzero integral, and the transform cannot vanish at all the points $x_i$.
5. As $n - 1 - \psi^\Xi_n \ge (2K-1)(1 + \mathcal{S}(\mathcal{F})) > (2K-2) + (2K-1)\mathcal{S}(\mathcal{F})$, it follows that $h = 0$ and $\zeta_1 = \zeta_2$.

## Sources

- Jeffrey P. Spence, John A. Kamm and Yun S. Song, "The Site Frequency Spectrum for General Coalescents", *Genetics* 202(4) (2016), 1549–1561. <https://doi.org/10.1534/genetics.115.184101>
- Preprint version (the locators in this item follow its numbering): Jeffrey P. Spence, John A. Kamm and Yun S. Song, "The site frequency spectrum for general coalescents", Genetics 202 (2016); arXiv:1510.05631, Section 4 (identifiability theorems for point-mass, Beta and growth-versus-multiple-merger models, monotonicity lemma, and the size-history theorem), <https://doi.org/10.48550/arXiv.1510.05631>.
- A. Bhaskar and Y. S. Song, "Descartes' rule of signs and the identifiability of population demographic models from genomic variation data", *Annals of Statistics* 42 (2014), 2469–2493, <https://doi.org/10.1214/14-AOS1264>; read in arXiv:1309.5056v3, <https://arxiv.org/abs/1309.5056>: Section 2.3 (Definitions 2–4 and Lemma 2) and Section 3 (proofs of Lemma 2 and Theorem 5).
