# Control-lag recursion for SCAFFOLD

Let $d$ be a nonnegative integer, let $N$ and $K$ be positive integers, let $S\in\{1,\ldots,N\}$, and let $f_i:\mathbb R^d\to\mathbb R$ be differentiable client objectives. Put $f=N^{-1}\sum_{i=1}^N f_i$, and fix $x^*\in\arg\min_x f(x)$. Assume that, for every client $i$ and every $x,y\in\mathbb R^d$,

$$
f_i(y)\ge f_i(x)+\langle\nabla f_i(x),y-x\rangle
+\frac{\mu}{2}\|y-x\|^2,
\qquad \mu\ge0,
$$

$$
\|\nabla f_i(x)-\nabla f_i(y)\|\le\beta\|x-y\|,
\qquad \beta>0,
$$

and that the stochastic gradient $g_i(x)=\nabla f_i(x;\zeta_i)$ satisfies

$$
\mathbb E_{\zeta_i}[g_i(x)]=\nabla f_i(x),
\qquad
\mathbb E_{\zeta_i}\|g_i(x)-\nabla f_i(x)\|^2\le\sigma^2,
\qquad \sigma^2\ge0.
$$

These are assumptions A3–A5 of Karimireddy et al. (2020), Appendix B.1. They are used in the following form. Every evaluation of a stochastic gradient takes a fresh draw, for each client, round and local step, and also on the local paths of clients that do not participate: given all cohorts and all evaluations made before it, $g_i$ has mean $\nabla f_i$ at the current input, and its error has second moment at most $\sigma^2$. The cohorts of the rounds are uniform, independent of each other and independent of all draws.

Run [SCAFFOLD](scaffold-control-variate-algorithm.md) with updates (18)–(21), including the option-II control update (19). In round $r\ge1$, $x^{r-1}$ is the preceding server model, $y_{i,0}^r=x^{r-1}$, and $y_{i,k}^r$ is client $i$'s model after local step $k$. A uniformly sampled subset $\mathcal S^r\subseteq\{1,\ldots,N\}$ of size $S$ participates. A participating client replaces its control variate by $K^{-1}\sum_{k=1}^K g_i(y_{i,k-1}^r)$; a nonparticipating client retains $c_i^{r-1}$. The local models for nonparticipating clients are defined by the same local updates for the analysis.

Let $\eta_l$ and $\eta_g$ be the local and global step sizes, and put $\widetilde\eta=K\eta_l\eta_g$. Let the initial control variates $c_i^0$ be deterministic. Put $h_i^0=c_i^0$ and, for $t\ge1$,

$$
h_i^t=\frac1K\sum_{k=1}^K\nabla f_i(y_{i,k-1}^t)\ \text{ if }i\in\mathcal S^t,
\qquad
h_i^t=h_i^{t-1}\ \text{ if }i\notin\mathcal S^t.
$$

So $h_i^t$ is the control variate $c_i^t$ with exact gradients in place of the stochastic ones, taken at the inputs of the last round in which client $i$ participated; before its first participation $h_i^t=c_i^0$. Define

$$
\mathcal E_r
=\frac1{KN}\sum_{i=1}^N\sum_{k=1}^K
\mathbb E\|y_{i,k}^r-x^{r-1}\|^2,
\qquad
\mathcal C_t
=\frac1N\sum_{i=1}^N
\mathbb E\|h_i^t-\nabla f_i(x^*)\|^2,
\quad t\in\{r-1,r\}.
$$

The source's control lag (24) has the unconditional mean $\mathbb E[c_i^t]$ in place of $h_i^t$. The lag used here keeps the random round of the last participation, as the [bound on the server update](scaffold-server-update-second-moment-bound.md) needs. The source states the recursion below, its Lemma 12, for its own lag; for this one it is derived here.

For every $\widetilde\eta\in[0,1/\beta]$, the control lag satisfies

$$
\mathcal C_r
\le
\left(1-\frac SN\right)\mathcal C_{r-1}
+\frac SN
\left(
4\beta\bigl(\mathbb E[f(x^{r-1})]-f(x^*)\bigr)
+2\beta^2\mathcal E_r
\right).
$$

## Depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)

## Proof depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)

## Expansion

- Prove that, given the past and the local path of client $i$ in round $r$, $h_i^r$ is $\frac1K\sum_{k=1}^K\nabla f_i(y_{i,k-1}^r)$ with probability $S/N$ and $h_i^{r-1}$ otherwise. Deduce $\mathbb E\|h_i^r-\nabla f_i(x^*)\|^2=(1-S/N)\,\mathbb E\|h_i^{r-1}-\nabla f_i(x^*)\|^2+\frac SN\,\mathbb E\bigl\|\frac1K\sum_{k=1}^K\nabla f_i(y_{i,k-1}^r)-\nabla f_i(x^*)\bigr\|^2$ (derived here).
- Prove that $\mathbb E[c_i^r]=\mathbb E[h_i^r]=(1-S/N)\mathbb E[c_i^{r-1}]+\frac S{KN}\sum_{k=1}^K\mathbb E[\nabla f_i(y_{i,k-1}^r)]$ for every client $i$ (Karimireddy et al., 2020, Appendix E.1, proof of Lemma 12). This identity of means does not determine $\mathcal C_r$.
- Prove that $\|q^{-1}\sum_{j=1}^q v_j\|^2\le q^{-1}\sum_{j=1}^q\|v_j\|^2$ for every positive integer $q$ and vectors $v_1,\ldots,v_q\in\mathbb R^d$ (Karimireddy et al., 2020, Appendix B.2, Lemma 3.2).
- Prove that $\mathcal C_r\le(1-S/N)\mathcal C_{r-1}+\frac S{N^2K}\sum_{i=1}^N\sum_{k=1}^K\mathbb E\|\nabla f_i(y_{i,k-1}^r)-\nabla f_i(x^*)\|^2$, by the first step and Jensen's inequality over the $K$ local steps (compare Karimireddy et al., 2020, Appendix E.1, proof of Lemma 12, for the lag (24)).
- Prove that $\|\nabla f_i(y)-\nabla f_i(x^*)\|^2\le2\|\nabla f_i(x)-\nabla f_i(x^*)\|^2+2\|\nabla f_i(y)-\nabla f_i(x)\|^2$ for every client $i$ and every $x,y\in\mathbb R^d$ (Karimireddy et al., 2020, Appendix E.1, proof of Lemma 12).
- Prove that $\|\nabla f_i(y_{i,k-1}^r)-\nabla f_i(x^{r-1})\|^2\le\beta^2\|y_{i,k-1}^r-x^{r-1}\|^2$ for every client $i$ and local step $k$ (Karimireddy et al., 2020, Appendix B.1, equation (7)).
- Prove that $\frac1{KN}\sum_{i=1}^N\sum_{k=1}^K\mathbb E\|y_{i,k-1}^r-x^{r-1}\|^2\le\mathcal E_r$ (Karimireddy et al., 2020, Appendix E.1, proof of Lemma 12).
- Prove that $(2\beta N)^{-1}\sum_{i=1}^N\|\nabla f_i(x)-\nabla f_i(x^*)\|^2\le f(x)-f(x^*)$ (used without proof in Karimireddy et al., 2020, Appendix B.1, equation (9), citing Nesterov, 2018, Theorem 2.1.5).

## Sources

S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, SCAFFOLD: Stochastic controlled averaging for federated learning, Proceedings of the 37th International Conference on Machine Learning, PMLR 119, 2020, 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html): published supplement, Appendix B.1, assumptions A3–A5 and equations (7)–(9); Appendix B.2, Lemma 3; Appendix E, equations (18)–(21); Appendix E.1, equations (23)–(24) and Lemma 12.
