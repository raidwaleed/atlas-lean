# Itô integral against a one-dimensional G-Brownian motion

Let $B = (B_t)_{t \ge 0}$ be a [one-dimensional G-Brownian motion](one-dimensional-g-brownian-motion.md) on a sublinear expectation space $(\Omega, \mathcal{H}, \mathbb{E})$, let $\overline{\sigma} \ge 0$ be the square root of its upper variance $\mathbb{E}[B_1^2]$, and let $T > 0$.

For $X \in \mathcal{H}$ put $\|X\| = \mathbb{E}[X^2]^{1/2}$. This is a seminorm on $\mathcal{H}$. Let $\overline{\mathcal{H}}$ be the completion of $\mathcal{H}$ for it: a Banach space with a linear map $\mathcal{H} \to \overline{\mathcal{H}}$ that preserves the seminorm and has dense image. The image of $X$ is again denoted by $X$.

A *simple process* is a function $\eta : [0, T) \times \Omega \to \mathbb{R}$ of the form

$$\eta_t = \sum_{k=0}^{N-1} \xi_k\, 1_{[t_k, t_{k+1})}(t), \qquad 0 = t_0 < t_1 < \dots < t_N = T, \quad N \ge 1,$$

where each $\xi_k$ equals $\varphi_k(B_{s_1}, \dots, B_{s_m})$ for some integer $m \ge 1$, some times $0 \le s_1 \le \dots \le s_m \le t_k$ and some $\varphi_k \in C_{l.Lip}(\mathbb{R}^m)$ ([Peng's test functions](../sublinear-expectation-spaces/is-loc-lip.md)); the number $m$ and the times may depend on $k$. Then $\int_0^T \eta_t^2\,dt = \sum_{k} \xi_k^2\,(t_{k+1} - t_k)$ and

$$I(\eta) = \sum_{k=0}^{N-1} \xi_k\,(B_{t_{k+1}} - B_{t_k})$$

belong to $\mathcal{H}$, and $I(\eta)$ depends on the process $\eta$ alone, not on the way it is written. The simple processes form a vector space, $\|\eta\|_T = \mathbb{E}\big[\int_0^T \eta_t^2\,dt\big]^{1/2}$ is a seminorm on it, $I$ is linear, and for every simple process $\eta$

$$\mathbb{E}\big[I(\eta)^2\big] \le \overline{\sigma}^2\, \mathbb{E}\Big[\int_0^T \eta_t^2\,dt\Big].$$

By this bound $I$ extends in exactly one way to a continuous linear map from the completion $\overline{\mathcal{M}}_T$ of the space of simple processes for $\|\cdot\|_T$ to $\overline{\mathcal{H}}$, and the extension satisfies $\|I(\eta)\| \le \overline{\sigma}\, \|\eta\|_T$ for all $\eta \in \overline{\mathcal{M}}_T$, where $\|\cdot\|$ and $\|\cdot\|_T$ also denote the norms of the completions. The element $I(\eta)$ of $\overline{\mathcal{H}}$ is called the *Itô integral* of $\eta$ against $B$ and is written $\int_0^T \eta_t\,dB_t$.

## Expansion

For the bound put $\Delta_k = B_{t_{k+1}} - B_{t_k}$, $\delta_k = t_{k+1} - t_k$ and $S_k = \sum_{j < k} \xi_j \Delta_j$, and let $Z_k = S_k^2 - \overline{\sigma}^2 \sum_{j < k} \xi_j^2\,\delta_j$. Then $Z_{k+1} = Z_k + 2 S_k \xi_k \Delta_k + \xi_k^2\,(\Delta_k^2 - \overline{\sigma}^2 \delta_k)$, where $Z_k$, $S_k$ and $\xi_k$ are functions in $C_{l.Lip}$ of finitely many values $B_s$ with $s \le t_k$. The increment $\Delta_k$ is independent from the vector of these values, $\mathbb{E}[\Delta_k] = \mathbb{E}[-\Delta_k] = 0$ and $\mathbb{E}[\Delta_k^2] = \overline{\sigma}^2 \delta_k$. Evaluating first with these values held fixed gives $\mathbb{E}[Z_{k+1}] \le \mathbb{E}[Z_k]$. Hence $\mathbb{E}[Z_N] \le 0$, and the bound follows by subadditivity. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Peng's lecture notes for the Itô integral against G-Brownian motion and its second-moment bound, compare the statement with them and give the place.

## Depends on

- [One-dimensional G-Brownian motion](one-dimensional-g-brownian-motion.md)
- [Sublinear expectation space](../sublinear-expectation-spaces/sublinear-expectation-space.md)
- [Peng's test-function class $C_{l.Lip}$](../sublinear-expectation-spaces/is-loc-lip.md)

## Proof depends on

- [Identically distributed random vectors](../sublinear-expectation-spaces/ident-distrib.md)
- [Independence under a sublinear expectation](../sublinear-expectation-spaces/indep-from.md)
- [A G-normal random variable has zero upper mean](../g-normal-distribution/expectation-eq-zero.md)
- [A G-normal random variable has zero lower mean](../g-normal-distribution/expectation-neg-eq-zero.md)

## Sources

- S. Peng, *Nonlinear Expectations and Stochastic Calculus under Uncertainty*, arXiv:1002.4546v1, 2010 (not read; unverified).
