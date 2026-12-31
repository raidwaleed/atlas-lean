# Inverse-logarithmic minimax lower bound for SFS-based size-history estimation

**Setting.** Data are the derived-allele counts at $s$ independent segregating sites in a sample of $n$ individuals, drawn i.i.d. from the SFS distribution $q^{(\eta)}_n$ of Kingman's coalescent with population-size history $\eta$, normalized by $\eta(0)=N_0$ (histories related by $\zeta(t)=\kappa\,\eta(t/\kappa)$ give the same SFS). An estimator $\hat\eta$ is any map from the empirical SFS to a size history; the loss is the truncated $L_1$ distance

$$
\|\eta_a-\eta_b\|_{1,T}=\int_0^T|\eta_a(t)-\eta_b(t)|\,dt .
$$

For $\varepsilon,\delta>0$ let $\mathcal M_{I,J}(\varepsilon,\delta)$ be the bottleneck family of $2^J$ piecewise-constant histories (identical for the first $I$ epochs, minimum size $\varepsilon$ attained in epoch $I$ of duration $t_b$, then size $h$ or $h+\delta$ with $h>\varepsilon$, and nondecreasing steps of size $0$ or $\delta$ at later change points spaced $t_a$ apart), with the change points (and so $I$, $t_b$ and $t_a$), the sizes of the first $I-1$ epochs and $h$ fixed. If $n\ge2(I+J)$, the histories of a fixed such family have distinct SFS distributions: with at most $I+J$ constant pieces, [each is determined by its SFS distribution up to the rescaling above](../sign-change-complexity-and-demographic-identifiability/identifiability-of-piecewise-exponential-demographies-from-the-sfs.md), and $\eta(0)=N_0$ forces $\kappa=1$. The minimax risk of the family then tends to $0$ exponentially fast in $s$. For smaller $n$ this can fail: for $n=2$ [every segregating site has exactly one derived allele](../site-mass-two.md), so all these histories have the same SFS distribution and the risk does not depend on $s$. The bounds below hold for the families taken over all step sizes and bottleneck sizes, which the proofs choose depending on $s$. Let $\mathcal M_{I,J}=\bigcup_{\delta>0}\mathcal M_{I,J}(\varepsilon,\delta)$ for a given $\varepsilon$, and $\mathcal M^M_{I,J}=\{\eta\in\bigcup_{\varepsilon,\delta>0}\mathcal M_{I,J}(\varepsilon,\delta):\|\eta\|_\infty<M\}$. For $I=1$ the normalization $\eta(0)=N_0$ fixes $\varepsilon=N_0$, so the bottleneck size can vary only for $I\ge2$.

**Theorem (non-asymptotic bound).** If $J>8$ and $T\ge t_{I+J-1}+t_a$, then

$$
\inf_{\hat\eta}\sup_{\eta\in\mathcal M_{I,J}}\mathbb{E}_\eta\|\hat\eta-\eta\|_{1,T}\ge C\,t_a\,\frac{(J-8)^2}{J}\,\frac{\varepsilon}{s}\,e^{t_b/\varepsilon}
$$

for a positive constant $C$.

**Theorem (bounded histories).** Let $I\ge2$, let $h$ and the sizes of the first $I-1$ epochs be less than $M$, and let $J>8$ and $T\ge t_{I+J-1}+t_a$. Then, for all sufficiently large $s$,

$$
\inf_{\hat\eta}\sup_{\eta\in\mathcal M^M_{I,J}}\mathbb{E}_\eta\|\hat\eta-\eta\|_{1,T}\ge C'\,\frac{(J-8)^2}{J}\,\frac{t_b\,t_a}{\log s}
$$

for a positive constant $C'$. How large $s$ must be depends on $J$, the change points, the fixed sizes, $h$ and $M$, but not on $n$.

**Corollary.** Under the same conditions on $I$, $h$ and the fixed sizes, let $\mathcal M^M_{I,\star}=\bigcup_{J\ge1}\mathcal M^M_{I,J}$, with the same $t_I$ and $t_a$ for every $J$, and let $T\ge t_I+t_a$, that is, $T\ge t_{I+J-1}+t_a$ for some $J\ge1$. Then, for all sufficiently large $s$,

$$
\inf_{\hat\eta}\sup_{\eta\in\mathcal M^M_{I,\star}}\mathbb{E}_\eta\|\hat\eta-\eta\|_{1,T}\ge C''\,(T-t_I)\,\frac{t_b}{\log s}
$$

for a positive constant $C''$. How large $s$ must be depends only on $t_b$, the fixed sizes, $h$ and $M$.

The minimax rate is therefore at best $1/\log s$, exponentially slower than the parametric $s^{-1/2}$ rate, and the bounds do not depend on $n$: for a fixed number of segregating sites, sequencing more individuals cannot bring the minimax error below them.

## Depends on

- [KL divergence bound between SFS distributions of size histories](kl-divergence-bound-between-sfs-distributions-of-size-histories.md)

## Expansion

Fano's method: if $r$ hypotheses are pairwise $\alpha_r$-separated in the loss and have pairwise KL divergence at most $\beta_r$ per observation, then any estimator from $s$ observations has worst-case risk at least $\frac{\alpha_r}{2}\big(1-\frac{s\beta_r+\log2}{\log r}\big)$. Instead of the pairwise bound it is enough that each hypothesis has KL divergence at most $\beta_r$ from one common reference distribution, which need not be a hypothesis: the average of these divergences bounds the mutual information between the hypothesis and an observation. By the Varshamov–Gilbert bound, $\mathcal M_{I,J}$ contains $r\ge2^{J/8}$ histories whose step patterns differ in at least $J/8$ positions, giving $L_1$ separation of order $J\delta t_a$, while the KL divergence is at most $J(\delta/\varepsilon)e^{-t_b/\varepsilon}$. The [KL bound for the bottleneck family](kl-divergence-bound-between-sfs-distributions-of-size-histories.md) covers two members only if, after the bottleneck, every size of the first is at most every size of the second. A reference that covers all members is the history with the same first $I$ epochs and the constant size $h+J\delta$ afterwards: no size of a member exceeds it there, so the general bound of that page applies from each member to the reference, and comparing expected tree lengths as for two members gives the same upper bound. Choosing $\delta=(J-8)\log2\cdot(\varepsilon/s)e^{t_b/\varepsilon}/(16J)$ keeps $s\beta_r$ below a fraction of $\log r$ and yields the first bound. For bounded histories, the largest size $h+J\delta$ must stay below $M$. With $I\ge2$ the bottleneck size can vary while $\eta(0)=N_0$ stays fixed. Take $\varepsilon=t_b/\log s$, which for large $s$ is smaller than $h$ and the other fixed sizes. Then $e^{t_b/\varepsilon}=s$ and $\varepsilon e^{t_b/\varepsilon}/s=t_b/\log s$, so the $\delta$ above is of order $1/\log s$, which keeps $h+J\delta$ below $M$ for large $s$, and the first bound becomes the $t_bt_a/\log s$ rate. Taking $J$ proportional to $(T-t_I)/t_a$ gives the corollary for $T\ge t_I+9t_a$: with $x=(T-t_I)/t_a$ and $J=\lfloor x\rfloor\ge9$, the factor $(J-8)^2/J$ is at least $J/81\ge x/90$. When fewer intervals fit, two histories with $J=1$ are enough. They work for every $T\ge t_I+t_a$, and how large $s$ must be does not depend on $T$. Take $\varepsilon=t_b/\log s$ and $\delta=\varepsilon/4$, and let the size after $t_I$ be $h$ in the first history and $h+\delta$ in the second. The KL bound covers this ordered pair: from the first to the second, the divergence between the laws of $s$ independent sites is at most $s(\delta/\varepsilon)e^{-t_b/\varepsilon}=1/4$, so by Pinsker's inequality their total variation distance is at most $1/\sqrt8$. The histories are $\delta(T-t_I)$ apart in the loss, so the worst-case risk is at least $\frac12(1-1/\sqrt8)\,\delta(T-t_I)$, which is of order $(T-t_I)t_b/\log s$.

## Sources

- Jonathan Terhorst and Yun S. Song, *Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum*, *Proceedings of the National Academy of Sciences* 112 (2015), 7677–7682, <https://doi.org/10.1073/pnas.1503717112>; preprint arXiv:1505.04228, <https://doi.org/10.48550/arXiv.1505.04228>. Numbering of the arXiv version: Theorems 4, 5 and 7 (Fano's method), Corollary 6.
