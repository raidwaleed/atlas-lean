# Selectivity of a neuron chosen from its stimulus

Let $n,M\in\mathbb N$ and $0<D<\tfrac12$. Let $x$ and $x_1,\dots,x_M$ be independent stimuli with the [uniform law on the closed unit ball](uniform-stimulus-law.md) of $\mathbb R^n$. Let $w:\mathbb R^n\to\mathbb R^n$ and $\theta:\mathbb R^n\to\mathbb R$ be measurable functions such that $(w(x),\theta(x))$ lies in the [parameter cylinder](parameter-cylinder.md) $\Omega_D(x)$ whenever $D<\|x\|\le1$. Then

$$\mathbb P\bigl(\langle w(x),x\rangle>\theta(x)\ \text{and}\ \langle w(x),x_i\rangle\le\theta(x)\ \text{for}\ i=1,\dots,M\bigr)\ \ge\ \sup_{0<\varepsilon<1-2D}\bigl(1-(1-\varepsilon)^n\bigr)\Bigl(1-\tfrac12\rho(\varepsilon,D)^{n/2}\Bigr)^{M},$$

where

$$\rho(\varepsilon,D)=1-\Bigl(\frac{1-\varepsilon-2D}{1+D}\Bigr)^2 .$$

The weights and the threshold depend on the relevant stimulus $x$ alone, not on the background stimuli. The bound holds for each such choice of functions; it does not say that all choices succeed at the same time.

## Remarks

The source's claims beyond the statement above. Tyukin et al. consider an Oja-type plasticity rule $\dot w=\alpha\,v(s,w,\theta)\,y\,(s-wy)$ with $y=\langle w,s\rangle$, as a way of forming selective neurons by learning (Section 3, rule (10)) (not read; unverified). In their simulations neurons confuse stimuli in low dimension ($n<6$), while for a few tens of inputs the selectivity of a single neuron becomes almost certain (not read; unverified).

## Sources

- I. Tyukin, A. N. Gorban, C. Calvo, J. Makarova, V. A. Makarov, "High-Dimensional Brain: A Tool for Encoding and Rapid Learning of Memories by Single Neurons", Bulletin of Mathematical Biology 81 (2019) 4856–4888, <https://doi.org/10.1007/s11538-018-0415-5>, Section 3, Theorem 1, (16) and bound (17), and Appendix B (not read; unverified). The reading for one measurable choice of the parameters at a time, and the supremum over $\varepsilon$ for it, are derived here.
