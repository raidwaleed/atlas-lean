
# Growth and creative destruction on the balanced growth path

In the general equilibrium of the model of [entrepreneurs with geometric Brownian productivity](entrepreneurs-with-geometric-brownian-productivity.md), a fixed population $\bar N > 1$ consists, at every time $t \in \mathbb R$, of production workers $L_t$, researchers $R_t$ and a unit measure of entrepreneurs, so $L_t + R_t + 1 = \bar N$; write $\bar L = \bar N - 1$. Let $\lambda > 0$, $\bar z \in [0, 1)$ and $\gamma > 1$ be constants. The aggregate rung $n_t$ of the quality ladder is assumed to be a differentiable function of time with $\dot n_t = \lambda (1 - \bar z) R_t$. The rate $\delta$ of creative destruction in the model of entrepreneurs is constant and equals $\dot n_t$ at every $t$. Output is $Y_t = \gamma^{n_t} X_t^\alpha L_t$, with $\alpha$ a real constant and $X_t > 0$ the mean of entrepreneurs' human capital. These equations are assumptions here.

**Theorem.** If researchers are a constant share $R_t = \bar s \bar L$ with $0 < \bar s < 1$, and $X_t$ is constant, then

$$\delta = \lambda (1 - \bar z)\, \bar s \bar L, \qquad \frac{\dot Y_t}{Y_t} = \lambda (1 - \bar z)\, \bar s \bar L \log \gamma \quad \text{for every } t.$$

## Remarks

The source's claims beyond the statement above. Researchers find new ideas at Poisson rate $\lambda > 0$ each, and a fraction $\bar z \in [0, 1)$ of new ideas is blocked. Each implemented idea moves every variety up the quality ladder by the factor $\gamma > 1$, so the rung $n_t$ satisfies $\dot n_t = \lambda (1 - \bar z) R_t$, and the rate of creative destruction is $\delta_t = \dot n_t$, here the constant $\delta$.

The declaration takes $\lambda, \bar z, \bar N$ to be real and proves both identities under the displayed equations, $0 < \bar s < 1$, $\gamma > 1$, constant positive $X_t$, and the model's requirement $\delta \ge 0$; for $\bar N = 1$ output is identically zero, and the second identity holds only with the convention $0/0 = 0$; the first identity uses neither $X_t$ nor $L_t$.

## Proof sketch

(outline; not compared with the source's proof)

The proof is differentiation; it cites no outside theorem.

With $R_t = \bar s \bar L$, $\delta_t = \dot n_t = \lambda (1 - \bar z) \bar s \bar L$. With $X_t$ and $L_t$ constant, $\log Y_t = n_t \log \gamma + \text{const}$, so $\dot Y_t/Y_t = \dot n_t \log \gamma$. Since the population is fixed, output per person grows at the same rate.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.D (the labor constraint (21) and the innovation rate (22) and (23)), Proposition 4 (the output equation (24)), and Proposition 5 with (28) and (29). This page takes the output equation (24) as given; Proposition 4 gives it for the monopolistically competitive equilibrium, under its assumption $\alpha = (1 - \theta)/\theta$, where $\theta \in (0, 1)$ is the exponent of the final-good aggregator (19).
