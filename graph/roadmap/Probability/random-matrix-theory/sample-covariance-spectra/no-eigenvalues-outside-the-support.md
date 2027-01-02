# Bai-Silverstein no-eigenvalues-outside-the-support theorem

For sample covariance matrices with finite fourth moments, almost surely no eigenvalues eventually fall in an interval that stays at positive distance outside the support of the finite-ratio limit laws.

**Theorem (Bai and Silverstein).** Let $p/N=c_N\to c\in(0,\infty)$, let $X_N=(X_{ij})_{i\le p,\,j\le N}$ be the upper-left block of one doubly infinite array $(X_{ij})_{i,j\ge1}$ of independent identically distributed complex entries with $EX_{11}=0$, $E|X_{11}|^2=1$, $E|X_{11}|^4<\infty$, and let $T_N$ be nonrandom $p\times p$ nonnegative definite Hermitian matrices with $\sup_N\|T_N\|<\infty$ whose empirical spectral distributions $H_N$ converge weakly to $H$. Let $B_N=N^{-1}T_N^{1/2}X_NX_N^*T_N^{1/2}$ and let $F^{c_N,H_N}$ be the generalized Marchenko-Pastur law with parameters $(c_N,H_N)$. Suppose $0<a<b$ and there is $\varepsilon>0$ such that the open interval $(a-\varepsilon,b+\varepsilon)$ is disjoint from the support of $F^{c_N,H_N}$ for all large $N$. Then

$$
P\Big(\text{no eigenvalue of }B_N\text{ lies in }[a,b]\text{ for all large }N\Big)=1 .
$$

## Expansion

The main step is the source's estimate in the gap: at height $v=\operatorname{Im}z$ equal to a small negative power of $N$, uniformly for $\operatorname{Re}z$ in a neighbourhood of $[a,b]$, the Stieltjes transforms $p^{-1}\operatorname{tr}(B_N-z)^{-1}$ differ from their finite-$N$ deterministic equivalents almost surely by $o(1/(Nv))$, less than the contribution of a single eigenvalue. It uses fourth-moment truncation and high-moment bounds on martingale differences. At one height the estimate does not exclude an eigenvalue in $[a,b]$: the eigenvalues far from $[a,b]$ contribute a background of order $v$ to the imaginary part, which is larger than $1/(Nv)$. The background is cancelled by comparing several heights. Take $v=N^{-1/(2K)}$ for a fixed large integer $K$ and the heights $\sqrt k\,v$, $1\le k\le K$; a linear combination of the estimates replaces the kernel $((x-\lambda)^2+v^2)^{-1}$ by $\prod_{k\le K}((x-\lambda)^2+kv^2)^{-1}$ and still has an error $o(1)$. Away from $[a,b]$ this kernel is bounded, so the empirical and deterministic contributions there differ by $o(1)$ because the two laws have the same limit; the deterministic equivalents carry no mass near $[a,b]$ by the fixed-gap hypothesis; and an eigenvalue in $[a,b]$ would contribute at least a fixed positive amount at $x$ equal to it. The companion exact-separation theorem (matching eigenvalue counts on both sides of the gap to population counts) is a separate result of the 1999 paper. Pages needed: refined Stieltjes transform estimates and the fourth-moment truncation lemma.

## Depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Silverstein-Bai generalized Marchenko-Pastur law](silverstein-bai-generalized-marchenko-pastur-law.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Silverstein-Bai generalized Marchenko-Pastur law](silverstein-bai-generalized-marchenko-pastur-law.md)

## Sources

- Z. D. Bai and J. W. Silverstein, No eigenvalues outside the support of the limiting spectral distribution of large-dimensional sample covariance matrices, Annals of Probability 26(1) (1998), 316-345, main theorem, <https://doi.org/10.1214/aop/1022855421>
- Z. Bai and J. W. Silverstein, Spectral Analysis of Large Dimensional Random Matrices, 2nd ed., Springer Series in Statistics, Springer (2010), Chapter 6 (Spectrum Separation), <https://doi.org/10.1007/978-1-4419-0661-8>
