# Stable projection formula for toral homoclinic points

**Lemma.** Let $n\ge 2$ and let $A\in\mathrm{GL}(n,\mathbb Z)$ be [hyperbolic](is-hyperbolic-linear.md), meaning that no complex eigenvalue of $A$ has modulus one. Write $\pi:\mathbb R^n\to\mathbb T^n=\mathbb R^n/\mathbb Z^n$ for the quotient map and $T_A$ for the torus automorphism defined by $T_A(\pi(v))=\pi(Av)$. Let $S_A=\{v:A^jv\to0\text{ as }j\to+\infty\}$ and $U_A=\{v:A^{-j}v\to0\text{ as }j\to+\infty\}$ be the stable and unstable subspaces of $\mathbb R^n$, respectively, and let $P_s$ be the projection onto $S_A$ along $U_A$, that is, the linear map with $P_sv\in S_A$ and $v-P_sv\in U_A$ for every $v\in\mathbb R^n$. A point $x\in\mathbb T^n$ satisfies $T_A^j x\to0$ as $|j|\to\infty$, $j\in\mathbb Z$, if and only if $x=\pi(P_s m)$ for some $m\in\mathbb Z^n$.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

*From $m$ to $x$.* Let $x=\pi(P_sm)$. Then $T_A^jx=\pi(A^jP_sm)\to0$ as $j\to+\infty$. As $\pi(m)=0$, also $x=-\pi(m-P_sm)$, so $T_A^{-j}x=-\pi(A^{-j}(m-P_sm))\to0$ as $j\to+\infty$.

*From $x$ to $m$.* Let $T_A^jx\to0$ as $|j|\to\infty$. For $j\ge0$ let $w_j$ be a lift of $T_A^jx$ whose coordinates have the distance to $0$ in $\mathbb R/\mathbb Z$ as absolute value; then $w_j\to0$. The vector $w_{j+1}-Aw_j$ is an integer vector and tends to $0$, so it is $0$ for all $j$ from some $J$ on. Hence $A^kw_J=w_{J+k}\to0$, and $x=\pi(s)$ with $s=A^{-J}w_J\in S_A$. In the same way $x=\pi(u)$ with $u\in U_A$. So $m=s-u$ is an integer vector. Since $A$ is hyperbolic, $S_A\cap U_A=\{0\}$. The vector $s-P_ss$ lies in both subspaces, and so does $P_su$; so $P_ss=s$ and $P_su=0$. Therefore $P_sm=s$ and $x=\pi(P_sm)$.

## Remarks

Manning and Schmidt describe these points as the images under $\pi$ of the intersections $S_A\cap(U_A+m)$ for integer vectors $m$ (not read; unverified). If $w$ belongs to this intersection, then $w\in S_A$ and $m-w\in U_A$. The unique decomposition of $m$ into its stable and unstable components therefore gives $w=P_s m$. Conversely, $m-P_s m\in U_A$, so $P_s m$ belongs to both $S_A$ and $U_A+m$.

## Sources

- A. Manning and K. Schmidt, [*Common Homoclinic Points of Commuting Toral Automorphisms*](https://doi.org/10.1007/bf02785584), *Israel Journal of Mathematics* **114** (1999), 289–299. [ESI Preprint 503 (1997)](https://www.esi.ac.at/preprints/esi503.pdf), §1, printed p. 1 (PDF p. 2), display immediately before (1.1) (not read; unverified).
