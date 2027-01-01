# Expected jump of V under uniform replacement

This page concerns one replacement event in an SIS epidemic on a fixed network of $n_0$ nodes, where one uniformly chosen node gets a fresh random infection probability. It answers how the expected value of the aggregate function $V$ changes across that event.

**Setting.** Let $x(t) \in [0,1]^{n_0}$ be the vector of infection probabilities of the $n_0$ nodes, and let the aggregate (Lyapunov) function be

$$
V(x) = \frac{1}{n_0}\|x\|^2 \in [0,1],
$$

where $\|\cdot\|$ is the Euclidean norm. At a replacement at time $t$, a uniformly chosen node is assigned a fresh infection probability drawn from a continuous law $\Theta$ on $[0,1]$ with mean $m$ and variance $\sigma^2$, and all other entries of $x$ keep their values. Here $x(t^-)$ and $x(t^+)$ are the states just before and just after the replacement.

**Proposition.** At a replacement, $\mathbb{E}[V(x(t^+))] - \mathbb{E}[V(x(t^-))] = \frac{1}{n_0}\bigl(\sigma^2 + m^2 - \mathbb{E}[V(x(t^-))]\bigr)$, for any inter-event dynamics.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Let $J$ be the replaced node. It is uniform on the $n_0$ nodes, independently of $x(t^-)$ and $\Theta$. Write $V^- = V(x(t^-))$ and $V^+ = V(x(t^+))$. Only entry $J$ changes, from $x_J(t^-)$ to $\Theta$, so

$$
V^+ = V^- + \frac{\Theta^2 - x_J(t^-)^2}{n_0} .
$$

Averaged over the uniform node $J$, the value $x_J(t^-)^2$ becomes $\frac{1}{n_0}\|x(t^-)\|^2 = V^-$. Hence

$$
\mathbb{E}[V^+ \mid x(t^-), \Theta] = V^- - \frac{V^-}{n_0} + \frac{\Theta^2}{n_0} .
$$

Averaging over $x(t^-)$ and $\Theta$, with $\mathbb{E}[\Theta^2] = \sigma^2 + m^2$, gives the identity. Only the state just before the replacement enters, so the dynamics between events play no role.

For the four results on replacement together (expected jump, pure replacement, first moment and second moment), the earlier page that held them cited Propositions 1–4, Lemma 2 and Theorem 1 of the preprint version. That joint reference is repeated here as it stood. It was not checked again, and it does not say which step uses Lemma 2.

## Sources

- Renato Vizuete, Paolo Frasca and Elena Panteley, "SIS Epidemics on Open Networks: A Replacement-Based Approximation", in *2024 European Control Conference (ECC)*, IEEE, 2024, 1602–1608, <https://doi.org/10.23919/ecc64448.2024.10591224>. Preprint version: arXiv:2403.16727 (2024), Section IV (replacement approximation), Proposition 2, <https://doi.org/10.48550/arXiv.2403.16727>.
