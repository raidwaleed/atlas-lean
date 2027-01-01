# Stable periodic limit sets and eventually periodic raster plots of the Beslon–Mazet–Soula network for generic parameters

Fix a number $N\ge1$ of neurons, a threshold $\theta>0$ and a leak rate $0\le\gamma<1$. For synaptic weights $W\in\mathbb R^{N\times N}$ and external currents $I^{\mathrm{ext}}\in\mathbb R^N$, let $F$ be the [update map](beslon-mazet-soula-update-map.md) of the Beslon–Mazet–Soula network with these parameters and $\mathcal M$ its [phase space](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). Write $\|V\|_\infty=\max_i|V_i|$, and let $\eta_t(x)\in\{0,1\}^N$ be the firing pattern of $x\in\mathcal M$ at time $t$: $\eta_{t,i}(x)=1$ if $F^t(x)_i\ge\theta$, and $\eta_{t,i}(x)=0$ otherwise.

There is a meagre set of Lebesgue measure zero in $\mathbb R^{N\times N}\times\mathbb R^N$ such that for all $(W,I^{\mathrm{ext}})$ outside it:

1. For every $x\in\mathcal M$, the set of accumulation points of the sequence $(F^t(x))_{t\ge0}$ is a stable periodic orbit. That is, it has the form $O=\{y,F(y),\dots,F^{p-1}(y)\}$ with $p\ge1$ and $F^p(y)=y$, and there is $\delta>0$ such that $\|F^t(V)-F^t(z)\|_\infty\le\gamma^t\|V-z\|_\infty$ for all $z\in O$, all $V\in\mathbb R^N$ with $\|V-z\|_\infty\lt\delta$ and all $t\ge0$.
2. For every $x\in\mathcal M$ the sequence of firing patterns $\eta_t(x)$ is eventually periodic.
3. The network eventually works as a finite automaton: there are $n\ge0$ and a map $\Phi:(\{0,1\}^N)^n\to\{0,1\}^N$ such that for every $x\in\mathcal M$ and all sufficiently large $t$

    $$\eta_t(x)=\Phi\bigl(\eta_{t-n}(x),\dots,\eta_{t-1}(x)\bigr).$$

The periods and the times before the periodic part have no bound that is common to all networks at positive [distance to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md). For each integer $k\ge2$, take one neuron with $\theta=1$, $\gamma=1-1/k$, external current $2/k$ and weight $-1-2/k$ on itself. Its distance to the threshold lies strictly between $0$ and $1/k$, from some time on its firing patterns have the least period $p_k=1+\min\{t:\ \gamma^t\le1/3\}$, and along the orbit of the point $-k$ of $\mathcal M$ it first fires at the time $s_k=\min\{t:\ (k+2)\gamma^t\le1\}$. The firing patterns along this orbit are periodic from the time $s_k-p_k+1$ on and from no earlier time. Both $p_k$ and $s_k-p_k$ tend to infinity with $k$.

## Depends on

- [Beslon–Mazet–Soula update map](beslon-mazet-soula-update-map.md): the map $F$.
- [Distance of the ω-limit set of the Beslon–Mazet–Soula network to the threshold](distance-of-the-beslon-mazet-soula-omega-limit-set-to-the-threshold.md): the phase space and the distance in the last paragraph.

## Proof depends on

- [Distance to the threshold of the Beslon–Mazet–Soula network for generic parameters](generic-periodicity-of-the-beslon-mazet-soula-spiking-network.md): the distance is positive outside a meagre null set.
- [Stable periodic regime of the Beslon–Mazet–Soula network](stable-periodic-regime-of-the-beslon-mazet-soula-network.md): the ω-limit set at positive distance.
- [Eventually periodic raster plots of the Beslon–Mazet–Soula network at positive distance to the threshold](eventually-periodic-raster-plots-of-the-beslon-mazet-soula-network.md): the orbits from $\mathcal M$ at positive distance.

## Proof sketch

Outside a meagre set of measure zero the distance $d$ of the ω-limit set $\Omega$ to the threshold is positive. Then $\Omega$ is finite, consists of periodic points and is stable with $\delta=d$. Every orbit from $\mathcal M$ approaches the orbit of a point $y\in\Omega$ and has the firing patterns of $y$ from some time $T$ on. This gives the first two claims.

For the third one, let $\mathcal M=[V_{\min},V_{\max}]^N$ and choose $n$ with $\gamma^n(V_{\max}-V_{\min})\lt d$. Let $y,y'\in\Omega$ have the same firing patterns at the times $0,\dots,n-1$. Then every entry of $F^n(y)-F^n(y')$ has absolute value less than $d$, and every entry of $F^n(y)$ is at distance at least $d$ from $\theta$. So $y$ and $y'$ have the same firing pattern at time $n$. This defines $\Phi$ on the pattern sequences of points of $\Omega$; elsewhere $\Phi$ is arbitrary.

In the example the potential after a firing is $-1$, and $t$ steps later, if the neuron has not fired since, it is $2-3\gamma^t$. The neuron fires again when this is at least $1$. Equality does not occur, since $3(k-1)^t=k^t$ has no solution. From $-k$ the potential is $2-(k+2)\gamma^t$ until the first firing.

## Expansion

- Check in the source, at Theorem 6 of Section 5.4, which parameters are called generic and what a stable periodic orbit is, and compare this with items 1 and 2.
- Check whether the source gives a bound on the number of past patterns in item 3, or an example with long periods and transients.

## Sources

- B. Cessac, "A discrete time neural network model with spiking neurons", *Journal of Mathematical Biology* 56 (2007), 311–345, <https://doi.org/10.1007/s00285-007-0117-3>. Preprint version: arXiv:0706.0077 (2007), Section 5.4, Theorem 6, and the section on two theorems about the structure of the ω-limit set, <https://doi.org/10.48550/arXiv.0706.0077>. The bound on the number of past patterns in item 3 and the example with one neuron are derived here.
