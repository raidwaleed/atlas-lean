# Sign-change radius of the constructed Fourier pair, as a statement

This is the statement that there is $\epsilon_0>0$ such that for every fixed $0<\epsilon<\epsilon_0$ and every sufficiently large dimension $d$ there are real radial Schwartz functions $f_-,f_+,f_0$ and a radius $R_{\epsilon,d}>0$ with $f_+>0$ everywhere, with $f_-<0<f_0$ wherever $|x|\ge R_{\epsilon,d}$, and with

$$\widehat{f_-}=f_+,\qquad \widehat{f_0}=f_0,\qquad f_-(0)=f_+(0)>0,\qquad f_0(0)=0,$$

and moreover

$$\lim_{\epsilon\downarrow0}\lim_{d\to\infty}\frac{R_{\epsilon,d}}{\sqrt d}=\frac1{\pi}.$$

The Fourier transform is the one of the [full Cohn–Elkies bound](../full-cohn-elkies-linear-program.md), with kernel $e^{-2\pi i x\cdot\xi}$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, as Theorem 4.1 (not read; unverified). The source is a preprint; no published version is listed. It also follows from Lewis's results on the Cohn–Elkies radius, by the steps under "Proof depends on"; that paper is a preprint too.

## Depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)

## Proof depends on

- The radius. Let $r_{\rm CE}(d)$ be the infimum of the $r>0$ for which some real Schwartz function $h$ on $\mathbb R^d$ has $\hat h\ge0$, $h(0)=\hat h(0)>0$ and $h(x)\le0$ whenever $|x|\ge r$. Then $r_{\rm CE}(d)/\sqrt d\to1/\pi$ (Lewis, Corollary 5.9), so $R_{\epsilon,d}=(1+\epsilon)\,r_{\rm CE}(d)$ has the iterated limit above, and every $\epsilon>0$ is allowed.
- The pair $f_-,f_+$, with strict signs (derived here, not stated in the sources). Take such an $h$ with $r<R_{\epsilon,d}$, made radial by averaging over rotations, and put $g(x)=h(x)e^{-\pi\eta|x|^2}-\delta e^{-\pi a|x|^2}$ with $0<a<\eta$ and $\delta>0$. Then $g<0$ for $|x|\ge r$. For small $\delta$ also $\hat g>0$ everywhere: $\hat g$ is the convolution of $\hat h$ with $\eta^{-d/2}e^{-\pi|\xi|^2/\eta}$, minus $\delta a^{-d/2}e^{-\pi|\xi|^2/a}$. Since $\hat h\ge0$ and $\hat h(0)>0$, the convolution is at least a positive multiple of $e^{-\pi(|\xi|+1)^2/\eta}$, and the subtracted term decays faster than that. For small $\eta$, and then small $\delta$, the number $\lambda$ with $\lambda^d=\hat g(0)/g(0)$ is close to $1$. So $f_-(x)=g(\lambda x)$ is negative for $|x|\ge R_{\epsilon,d}$, and $f_-(0)=\widehat{f_-}(0)>0$. Put $f_+=\widehat{f_-}$.
- The function $f_0$. The difference $F=f_+-f_-$ satisfies $\hat F=-F$ and $F(0)=0$, and $F>0$ for $|x|\ge R_{\epsilon,d}$. Put $f_0(x)=\int_1^\infty F(tx)\,t^{d/2-1}\,dt$ for $x\ne0$. This is also $-\int_0^1F(tx)\,t^{d/2-1}\,dt$, a smooth function that vanishes at $x=0$, and $f_0$ is its own Fourier transform (Lewis, Proposition 5.7). The first integral shows that $f_0$ is positive for $|x|\ge R_{\epsilon,d}$ and decays rapidly with all its derivatives.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §4, Theorem 4.1, p. 11, with the construction outlined in §4.1 (not read; unverified).
- A. Lewis, [*Soft-edge extremal theory for Fourier sign uncertainty and the Cohn–Elkies bound*](https://hexagonmath.org/2612.00838), preprint (2026): §5, Proposition 5.7 (the operator that takes $F$ to $f_0$) and Corollary 5.9 (the radius).
