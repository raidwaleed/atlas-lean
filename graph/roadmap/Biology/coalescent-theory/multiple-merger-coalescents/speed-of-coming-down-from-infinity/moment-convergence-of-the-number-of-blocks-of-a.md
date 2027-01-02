# Moment convergence of the number of blocks of a Λ-coalescent to the speed function

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) < \Lambda([0, 1])$ such that the
Λ-coalescent comes down from infinity, and let $N_t$ and $v$ be as in
[the almost sure asymptotics of the number of blocks](the-number-of-blocks-of-a-coalescent-is-asymptot.md). Then for every $d \in [1, \infty)$,

$$\lim_{s \downarrow 0} \mathbb E\Bigl[\,\sup_{0 < t \le s} \Bigl|\frac{N_t}{v(t)} - 1\Bigr|^d\,\Bigr] = 0 .$$

The case $d = 1$ already implies the almost sure statement: $X_s = \sup_{0 < t \le s} |N_t / v(t) - 1|$
decreases as $s \downarrow 0$, and by Fatou's lemma
$\mathbb E \lim_{s \downarrow 0} X_s \le \lim_{s \downarrow 0} \mathbb E X_s = 0$, so
$\lim_{s \downarrow 0} X_s = 0$ almost surely.

## Depends on

- [The number of blocks of a Λ-coalescent is asymptotic to the speed function](the-number-of-blocks-of-a-coalescent-is-asymptot.md)

## Expansion

A sound expansion follows the source proof of Theorem 2, which strengthens the martingale estimates used
for the almost sure statement. The hypothesis $\Lambda(\{0\}) < \Lambda([0, 1])$ is the source's standing
assumption that $\Lambda$ is not a multiple of $\delta_0$; the corresponding moment statement for
Kingman's coalescent is not part of this result. Use positive times $0<z<s\le s_0$ in the estimates below, with $s_0$ sufficiently small that $v(s_0)\ge1$. For the exponential estimates with support in $[0,1/4]$, normalize the total mass to one by rescaling time, and take $C>0$ large enough to bound both the drift correction in absolute value and the quadratic variation rate. Use the tail bounds involving $r(x;s)$ for $x>2K_0s$, with $K_0>0$ as below.

- Define the [Laplace exponent](psi.md) by $\psi(q)=\int_{[0,1]}K(q,x)\,\Lambda(dx)$, where $K(q,x)=(e^{-qx}-1+qx)/x^2$ for $x>0$ and $K(q,0)=q^2/2$ by continuity. Thus an atom at zero contributes $q^2\Lambda(\{0\})/2$. Set $v(t)=\inf\{u>0:\int_u^\infty dq/\psi(q)<t\}$ and $\tau_{n_0}=\inf\{t>0:N(t)\le n_0\}$. Choose $X_z$ by $N(z)=v(X_z+z)$. For $t\ge z$, stop at $T_z(t)=t\wedge\inf\{r\ge z:N(r)\le n_0\}$, so $T_z(t)=z$ if the level was hit before $z$. Write $h(s)\,ds=E[d\log N(s)\mid\mathcal F_s]+\psi(N(s))\,ds/N(s)$ for the drift correction of Proposition 7. Subtract this correction in the compensated log ratio:

    $$
    M_t=\log\frac{N(T_z(t))}{v(X_z+T_z(t))}+\int_z^{T_z(t)}\left(\frac{\psi(N(r))}{N(r)}-\frac{\psi(v(X_z+r))}{v(X_z+r)}-h(r)\right)\,dr.
    $$

    The sign cancels the residual drift, and the lower endpoint makes $M_z=0$ even after an earlier hit. For the definitions and estimates see Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 2, (3), and Section 3, (8), p. 5; Section 4, (17), p. 8, Proposition 7, p. 9, (29), p. 13, and (32), p. 16.
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is the larger of the integers of Lemmas 19 and 20, then $M$ is a martingale with $M_z=0$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 16).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as in the previous step, then for every $c>0$ the process $S^{(c)}_t=\exp\bigl(cM_t-c^2C(t-z)/2\bigr)$, $t\ge z$, with $C$ the constant of Proposition 7, is a supermartingale started from $S^{(c)}_z=1$ (used without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 16, citing Barlow, Jacka and Yor, 1986, Proposition 4.2.1).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then $P\bigl(\sup_{t\in[z,s]}M_t>x\bigr)\le\exp\bigl(-x^2/(2C(s-z))\bigr)$ for every $x>0$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, pp. 16–17).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then for every $c>0$ the process $S^{(-c)}_t=\exp\bigl(-cM_t-c^2C(t-z)/2-\frac{c^2}{2}\sum_{z<r\le t}(\Delta_rM)^2\bigr)$, $t\ge z$, is a supermartingale (used without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 17, citing Barlow, Jacka and Yor, 1986, Proposition 4.2.1).
- For $\operatorname{supp}(\Lambda)\subset[0,1/4]$, $\Lambda([0,1])=1$ and $n_0$ as above, derive a tail estimate for $\sum_{z<r\le t}(\Delta_rM)^2$ sufficient for the next step, with $K_0$ the constant of Lemma 20, treating large downward jumps of $M$ separately. An exponential supermartingale with the rate $e^{9c/4}K_0$ for every $c>0$ is not available: a merger of all $b$ blocks at once gives $\Delta M=-\log b$, and for large $c$ the term $e^{c(\log b)^2}$ exceeds $e^{9c/4}$ as soon as $\log b>3/2$ (compare Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, pp. 17–18, and Lemma 20, p. 25).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then $P\bigl(\inf_{t\in[z,s]}M_t<-x\bigr)=O(r(x;s-z))$ for $x>2K_0(s-z)$, where $r(x;s)=\exp\{-x\sqrt{\log[x/(K_0s)]}/4\}$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 18).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $n_0$ is as above, then $P\bigl(\sup_{0<t\le s}\bigl|\log\frac{N(t\wedge\tau_{n_0})}{v(t\wedge\tau_{n_0})}\bigr|\le2(x+Cs)\bigr)\ge1-O(r(x;s))$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, (33), p. 18, by Lemmas 9 and 10, pp. 11–12, and $\lim_{z\to0}X_z=0$, Lemma 11, p. 13).
- For $\operatorname{supp}(\Lambda)\subset[0,1/4]$, put $\Xi_s=\sup_{0<t\le s}|\log(N(t)/v(t))|$. Deduce $P(\Xi_s>2(x+Cs)+\log n_0)=O(r(x;s))$ for $x>2K_0s$. Indeed, after the stopping time, $1\le N(t)\le n_0$ and $1\le v(t)\le v(\tau_{n_0})$, so the stopped bound costs at most an extra $\log n_0$. This is the threshold obtained from the preceding estimate, rather than an unshifted estimate at $x$ (compare Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- For $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and $\Xi_s$ as in the previous step, prove the estimate without the shift: $P(\Xi_s>x)=O(r(x;s))$ for $0<s\le s_0$ and $x>2K_0s$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19). The previous step gives only about half of this exponent, because its threshold is larger than $2x$. An argument of our own follows the list.
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$, then for every $d\ge1$ there is $D(d)<\infty$ with $E\bigl(\sup_{0<t\le s}|N(t)/v(t)|^d\bigr)<D(d)$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, (34), p. 19).
- Prove that if $\operatorname{supp}(\Lambda)\subset[0,1/4]$, then for every $d\ge1$ there is $D(d)<\infty$ with $E\bigl(\sup_{0<t\le s}|N(t)/v(t)-1|^d\bigr)<D(d)$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that when $\operatorname{supp}(\Lambda)\subset[0,1/4]$ the bound (34) and the almost sure convergence $N(t)/v(t)\to1$ as $t\to0$ of Theorem 1 give, by dominated convergence, $\lim_{s\downarrow0}E\bigl[\sup_{0<t\le s}|N(t)/v(t)-1|^d\bigr]=0$ for every $d\ge1$ (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that the number-of-blocks processes of the $\Lambda$- and $\Lambda_{1/4}$-coalescents, with $\Lambda_{1/4}(dx)=\Lambda(dx)\mathbf 1_{[0,1/4]}(x)$, can be coupled so that $N_{1/4}(t)\ge N(t)$ for all $t\ge0$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19, from the coupling in the proof of Lemma 14, p. 15).
- Prove that $\sup_{0<t\le s}v_{1/4}(t)/v(t)<\infty$ (stated without proof in Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).
- Prove that the bound (34) for the $\Lambda_{1/4}$-coalescent implies (34), with a different constant $D(d)$, for the $\Lambda$-coalescent (Berestycki, Berestycki and Limic, 2012, arXiv:0807.4278v3, Section 4.3, p. 19).

**The estimate without the shift.** This argument is our own, not the source's. Let $\operatorname{supp}(\Lambda)\subset[0,1/4]$ and, as above, $\Lambda([0,1])=1$ and $0<z<s\le s_0$.

*Jumps.* When $k$ of $b$ blocks merge, $\log N$ falls by $j_{b,k}=\log(b/(b-k+1))$. Let $q_{b,k}$ be the total rate of these mergers. We first show that

$$J=\sup_{b\ge2}\,\sum_{k=2}^b q_{b,k}\,j_{b,k}^2\,e^{j_{b,k}^2}<\infty .$$

The part of $\Lambda$ on $(0,1/4]$ contributes $\int P(Y=k)\,p^{-2}\,\Lambda(dp)$ to $q_{b,k}$, where $Y$ is binomial with parameters $b$ and $p$. If $2\le Y\le b/2$, then $j_{b,Y}\le2(Y-1)/b\le1$, and $E[Y(Y-1)]=b(b-1)p^2$ bounds this part of the sum by a constant. The event $Y>b/2$, $Y\ge2$ has probability at most $2^{-b/2}E\bigl[2^Y\binom Y2\bigr]=2^{1-b/2}\,b(b-1)\,p^2(1+p)^{b-2}$, and there $j_{b,Y}\le\log b$. Since $1+p\le5/4<\sqrt2$, the factor next to $p^2$ decays exponentially in $b$, which outweighs the growth of $(\log b)^2e^{(\log b)^2}$. An atom at zero adds only mergers of two blocks, with rate $\binom b2\Lambda(\{0\})$ and $j_{b,2}\le2/b$.

*An exponential bound.* For $z\le t\le s$ let $U_t=\log\frac{N(t)}{N(z)}+\int_z^t\sum_kq_{N(r),k}\,j_{N(r),k}\,dr$ be the compensated change of $\log N$, without stopping. Let $\theta>0$. Since $e^y-1-y\le\frac12y^2e^{|y|}$ and $\theta j\le j^2+\theta^2/4$,

$$\sum_kq_{b,k}\bigl(e^{\pm\theta j_{b,k}}-1\mp\theta j_{b,k}\bigr)\le\tfrac12\theta^2e^{\theta^2/4}J\le A\,e^{\theta^2/2}\qquad\text{with }A=2J .$$

Given $N(z)$, the chain has finitely many states. So both processes $\exp\bigl(\pm\theta U_t-A\,e^{\theta^2/2}(t-z)\bigr)$ are supermartingales started from $1$, and the maximal inequality gives for every real $u$

$$P\Bigl(\sup_{z\le t\le s}|U_t|>u\Bigr)\le2\exp\bigl(-\theta u+A\,s\,e^{\theta^2/2}\bigr).$$

*The log ratio.* Put $L=\log(N/v)$. Since $v'=-\psi(v)$,

$$L_t=L_z+U_t+\int_z^t\Bigl(h(r)-\frac{\psi(N(r))}{N(r)}+\frac{\psi(v(r))}{v(r)}\Bigr)\,dr$$

with $h$ from the first step of the list. There is a constant $H$ with $|h|\le H$: above the level $n_0$ by Proposition 7, and at the finitely many levels up to $n_0$ because $h(r)$ depends only on $N(r)$. The function $\psi$ is convex with $\psi(0)=0$, so $\psi(q)/q$ does not decrease in $q$, and $\psi(N)/N-\psi(v)/v=aL$ with a bounded function $a\ge0$ on $[z,s]$. Hence $R=L-U$ satisfies $R'=h-a(U+R)$ and $R_z=L_z$. With the integrating factor $\exp\int_z^ta(r)\,dr$ this gives $|R_t|\le|L_z|+\sup_{[z,s]}|U|+Hs$, and so

$$\sup_{z\le t\le s}|L_t|\le|L_z|+2\sup_{z\le t\le s}|U_t|+Hs .$$

*Conclusion.* Let $z\downarrow0$. Then $L_z\to0$ by the almost sure statement, so for all $x>0$ and $\theta>0$

$$P(\Xi_s>x)\le2\exp\Bigl(-\tfrac12\theta(x-Hs)+A\,s\,e^{\theta^2/2}\Bigr).$$

For $x>2K_0s$ take $\theta=\sqrt{\log(x/(K_0s))}$. Then $e^{\theta^2/2}=\sqrt{x/(K_0s)}$ and $r(x;s)=e^{-\theta x/4}$. If $x/s$ is larger than a constant that depends only on $A$, $H$ and $K_0$, the exponent is at most $-\theta x/4$, which gives $P(\Xi_s>x)\le2r(x;s)$. For smaller $x/s$ both $x$ and $\theta$ are bounded, because $s\le s_0$. So $r(x;s)$ stays above a positive constant, and $P\le1$ is enough.

## Sources

- J. Berestycki, N. Berestycki and V. Limic, "The Λ-coalescent speed of coming down from infinity", Annals of Probability 38 (2010), 207–233, <https://doi.org/10.1214/09-AOP475>, preprint <https://arxiv.org/abs/0807.4278>, Section 3, Theorem 2, equation (11); proof in Section 4.3.
- J. Berestycki, N. Berestycki and V. Limic, "The Λ-coalescent speed of coming down from infinity", arXiv:0807.4278v3 (IMS electronic reprint of Annals of Probability 38(1) (2010), 207–233), read.
