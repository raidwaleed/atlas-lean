# Burkholder–Gundy square function inequality for discrete-time martingales

Let $1<p<\infty$. There are constants $c_p,C_p\in(0,\infty)$, depending on $p$ alone, such that the following holds for every probability space, every filtration $(\mathcal F_n)_{n\ge0}$ on it and every real-valued [martingale](../martingales-submartingales-and-supermartingales/martingale.md) $(f_n)_{n\ge0}$ with respect to $(\mathcal F_n)$. For $n\ge0$ put

$$S_n=\Big(f_0^2+\sum_{k=1}^n(f_k-f_{k-1})^2\Big)^{1/2}.$$

Then for every $n\ge0$, with expectations in $[0,\infty]$,

$$c_p\,E\big(S_n^p\big)\le E\big(|f_n|^p\big)\le C_p\,E\big(S_n^p\big).$$

Consequently, with $S=\sup_{n\ge0}S_n$,

$$c_p\,E\big(S^p\big)\le\sup_{n\ge0}E\big(|f_n|^p\big)\le C_p\,E\big(S^p\big).$$

## Expansion

Fix $n$. If $E(|f_n|^p)<\infty$, then $f_0,\dots,f_n$ are in $L^p$ by Jensen's inequality, and so is $S_n$; if $E(S_n^p)<\infty$, then $f_0$ and the increments up to time $n$ are in $L^p$, and so is $f_n$. So one may assume that all these variables are in $L^p$. For signs $\varepsilon_0,\dots,\varepsilon_n\in\{-1,1\}$ put $g_n^\varepsilon=\varepsilon_0f_0+\sum_{k=1}^n\varepsilon_k(f_k-f_{k-1})$. Burkholder's inequality for martingale transforms, applied to the martingale $f$ stopped at time $n$, bounds the $L^p$ norm of $g_n^\varepsilon$ by a constant times that of $f_n$. Since the transform of $g^\varepsilon$ by the same signs is $f$, the two norms can also be exchanged. Now take the mean of $E(|g_n^\varepsilon|^p)$ over the $2^{n+1}$ choices of signs. By Khintchine's inequality at each point of the probability space, this mean lies between two positive multiples of $E(S_n^p)$ that depend on $p$ alone. The last line of the statement follows by taking the supremum over $n$, with monotone convergence for $E(S_n^p)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Burkholder's article for the square function inequality for $1<p<\infty$, compare the statement with it and give the place.

## Depends on

- [Martingales, submartingales and supermartingales](../martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Burkholder's sharp martingale transform inequality](../stopping-times-and-martingale-problems/continuous-martingale-structure-theorems/burkholder-martingale-transform-inequality.md)
- [Khintchine inequality](../../concentration-inequalities/khintchine-inequality.md)

## Sources

- D. L. Burkholder, "Martingale transforms", *Annals of Mathematical Statistics* 37 (1966), 1494–1504 (not read; unverified).
