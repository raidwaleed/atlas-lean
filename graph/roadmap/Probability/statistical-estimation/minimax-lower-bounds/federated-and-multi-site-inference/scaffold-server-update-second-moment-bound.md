# Second-moment bound for the SCAFFOLD server update

Let $d$ be a nonnegative integer, let $N$ and $K$ be positive integers, let $S\in\{1,\ldots,N\}$, and let $f_i:\mathbb R^d\to\mathbb R$ be differentiable client objectives. Put $f=N^{-1}\sum_{i=1}^N f_i$, and fix $x^*\in\arg\min_x f(x)$. Assume that, for every client $i$ and every $x,y\in\mathbb R^d$,

$$
f_i(y)\ge f_i(x)+\langle\nabla f_i(x),y-x\rangle
+\frac{\mu}{2}\|y-x\|^2,
\qquad \mu\ge0,
$$

$$
\|\nabla f_i(x)-\nabla f_i(y)\|\le\beta\|x-y\|,
\qquad \beta\ge0,
$$

and that the stochastic gradient $g_i(x)=\nabla f_i(x;\zeta_i)$ satisfies

$$
\mathbb E_{\zeta_i}[g_i(x)]=\nabla f_i(x),
\qquad
\mathbb E_{\zeta_i}\|g_i(x)-\nabla f_i(x)\|^2\le\sigma^2,
\qquad \sigma^2\ge0.
$$

These are assumptions A3–A5 of Karimireddy et al. (2020), Appendix B.1. They are used in the following form. Every evaluation of a stochastic gradient takes a fresh draw, for each client, round and local step, and also on the local paths of clients that do not participate: given all cohorts and all evaluations made before it, $g_i$ has mean $\nabla f_i$ at the current input, and its error has second moment at most $\sigma^2$. The cohorts of the rounds are uniform, independent of each other and independent of all draws.

Run [SCAFFOLD](scaffold-control-variate-algorithm.md) with updates (18)–(21), including the option-II control update (19). In round $r\ge1$, $x^{r-1}$ is the preceding server model, $y_{i,0}^r=x^{r-1}$, $y_{i,k}^r$ is client $i$'s model after local step $k$, and $c_i^{r-1}$ is its preceding control variate. The participating clients form a uniformly sampled subset $\mathcal S^r\subseteq\{1,\ldots,N\}$ of size $S$. The local models for clients outside that subset are defined by the same local updates for the analysis. Let $\eta_l$ and $\eta_g$ be the local and global step sizes, and put $\widetilde\eta=K\eta_l\eta_g$.

Let the initial control variates $c_i^0$ be deterministic. Put $h_i^0=c_i^0$ and, for $t\ge1$,

$$
h_i^t=\frac1K\sum_{k=1}^K\nabla f_i(y_{i,k-1}^t)\ \text{ if }i\in\mathcal S^t,
\qquad
h_i^t=h_i^{t-1}\ \text{ if }i\notin\mathcal S^t.
$$

So $h_i^t$ is the control variate $c_i^t$ with exact gradients in place of the stochastic ones, taken at the inputs of the last round in which client $i$ participated; before its first participation $h_i^t=c_i^0$. Define the client drift and control lag by

$$
\mathcal E_r
=\frac1{KN}\sum_{i=1}^N\sum_{k=1}^K
\mathbb E\|y_{i,k}^r-x^{r-1}\|^2,
\qquad
\mathcal C_{r-1}
=\frac1N\sum_{i=1}^N
\mathbb E\|h_i^{r-1}-\nabla f_i(x^*)\|^2.
$$

The source's control lag (24) has the unconditional mean $\mathbb E[c_i^{r-1}]$ in place of $h_i^{r-1}$. That mean also averages over the random round of the last participation, and with it the bound below, Lemma 11 of the source, fails in general. For the lag defined here the bound is derived here.

For every $\widetilde\eta\ge0$, the second moment of the server displacement satisfies

$$
\mathbb E\|x^r-x^{r-1}\|^2
\le
8\beta\widetilde\eta^2
\bigl(\mathbb E[f(x^{r-1})]-f(x^*)\bigr)
+8\widetilde\eta^2\mathcal C_{r-1}
+4\widetilde\eta^2\beta^2\mathcal E_r
+\frac{12\widetilde\eta^2\sigma^2}{KS}.
$$

## Depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)

## Proof depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)

## Expansion

- Prove that the averaged stochastic-gradient noise in the server update has variance at most $\sigma^2/(KS)$ (Karimireddy et al., 2020, Appendix B.2, Lemma 4).
- Prove that the noise stored in the controls, $e_i=c_i^{r-1}-h_i^{r-1}$, satisfies $\mathbb E\|e_i\|^2\le\sigma^2/K$: a round with $i$ in its cohort replaces it by a fresh average of $K$ gradient errors, and any other round keeps it. Prove that the centred average $\frac1N\sum_{i=1}^Ne_i-\frac1S\sum_{i\in\mathcal S^r}e_i$ then has second moment at most $\sigma^2/(KS)$, because the cohort is uniform and independent of the past (derived here). The averaged controls themselves have no such variance bound, since the round of the last participation is random.
- Prove that $\|q^{-1}\sum_{j=1}^q v_j\|^2\le q^{-1}\sum_{j=1}^q\|v_j\|^2$ for every positive integer $q$ and vectors $v_1,\ldots,v_q\in\mathbb R^d$ (Karimireddy et al., 2020, Appendix B.2, Lemma 3.2).
- Prove that $(2\beta N)^{-1}\sum_{i=1}^N\|\nabla f_i(x)-\nabla f_i(x^*)\|^2\le f(x)-f(x^*)$ for $\beta>0$ (used without proof in Karimireddy et al., 2020, Appendix B.1, equation (9), citing Nesterov, 2018, Theorem 2.1.5).
- Prove that the server displacement equals $-\frac{\widetilde\eta}{KS}\sum_{i\in\mathcal S^r}\sum_{k=1}^K\bigl(g_i(y_{i,k-1}^r)-c_i^{r-1}+c^{r-1}\bigr)$, where $c^{r-1}=N^{-1}\sum_{i=1}^N c_i^{r-1}$ (Karimireddy et al., 2020, Appendix E.1, proof of Lemma 11).
- Put $v_i=h_i^{r-1}-\nabla f_i(x^*)$ and use $\sum_{i=1}^N\nabla f_i(x^*)=0$ to write the server displacement as $-\widetilde\eta(A_1+A_2+A_3+A_4)$. Here $A_1=\frac1{KS}\sum_{i\in\mathcal S^r}\sum_{k=1}^K(\nabla f_i(y_{i,k-1}^r)-\nabla f_i(x^{r-1}))$ is the local drift, $A_2=\frac1S\sum_{i\in\mathcal S^r}(\nabla f_i(x^{r-1})-\nabla f_i(x^*))$ the change of the gradients from the optimum, $A_3=\frac1N\sum_{i=1}^Nv_i-\frac1S\sum_{i\in\mathcal S^r}v_i$ the centred control error, and $A_4$ the averaged gradient noise of round $r$ plus the centred average of the $e_i$ (derived here).
- Prove that $\mathbb E\|A_3\|^2\le\mathcal C_{r-1}/S$, which is the sampling variance of the $v_i$, and that $\mathbb E\|A_4\|^2\le2\sigma^2/(KS)$, because the noise of round $r$ is orthogonal to the stored noise. Deduce the four-term estimate $\mathbb E\|x^r-x^{r-1}\|^2\le\frac{4\widetilde\eta^2}{KN}\sum_{i=1}^N\sum_{k=1}^K\mathbb E\|\nabla f_i(y_{i,k-1}^r)-\nabla f_i(x^{r-1})\|^2+8\beta\widetilde\eta^2(\mathbb E[f(x^{r-1})]-f(x^*))+4\widetilde\eta^2\mathcal C_{r-1}/S+8\widetilde\eta^2\sigma^2/(KS)$. With the last step below it is at most the stated bound, whose constants are those of the source (derived here; compare Karimireddy et al., 2020, Appendix E.1, proof of Lemma 11).
- Prove that $\|\mathbb E[c^{r-1}]\|^2\le\mathcal C_{r-1}$ for $c^{r-1}=N^{-1}\sum_{i=1}^N c_i^{r-1}$ (Karimireddy et al., 2020, Appendix E.1, proof of Lemma 11, where it is one of the two parts of the term with the constant $8$; the centred estimate above does not need it).
- Prove that $\frac1{KN}\sum_{i=1}^N\sum_{k=1}^K\mathbb E\|\nabla f_i(y_{i,k-1}^r)-\nabla f_i(x^{r-1})\|^2\le\beta^2\mathcal E_r$ (Karimireddy et al., 2020, Appendix E.1, proof of Lemma 11).

## Sources

S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, SCAFFOLD: Stochastic controlled averaging for federated learning, Proceedings of the 37th International Conference on Machine Learning, PMLR 119, 2020, 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html): published supplement, Appendix B.1, assumptions A3–A5 and equations (7)–(9); Appendix B.2, Lemmas 3–4; Appendix E, equations (18)–(21); Appendix E.1, equations (23)–(24) and Lemma 11.
