# Countdown laws for inhibitory PIF networks

This page applies the countdown description of stochastic spiking networks to inhibitory networks of noisy perfect integrate-and-fire (PIF) neurons with constant input and threshold. It asks what the reset and interaction random variables of these networks are.

**Perfect integrate-and-fire network.** Each neuron $i = 1, \dots, N$ has membrane potential $V^{(i)}$, which obeys $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$ between spikes. Here $\tau_i > 0$ is a time constant, $I_e^{(i)}$ is the external input current, $\sigma_i > 0$ is the noise intensity, and $W^{(1)}, \dots, W^{(N)}$ are independent standard Brownian motions. The potential itself therefore has drift $I_e^{(i)}(t)/\tau_i$ and noise coefficient $\sigma_i/\tau_i$. Neuron $i$ fires when $V^{(i)}$ reaches the threshold $\theta$. Its potential is then reset to $V_r^{(i)}$, and every neuron $j$ receiving the spike jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$, where $w_{ij}$ is the synaptic weight from $i$ to $j$. The network is *inhibitory* when every $w_{ij} \le 0$.

**Countdown process.** Let $X^{(i)}(t) \ge 0$ be the time remaining until neuron $i$ would next fire if it received no spike in the meantime. Between events $\frac{d}{dt}X^{(i)}(t) = -1$ for every $i$, and the next spike is fired by $i^* = \arg\min_j X^{(j)}(t)$ at time $t + X^{(i^*)}(t)$. At that spike:
- the firing neuron's countdown is redrawn from its *reset random variable* $Y^{(i^*)}$ (the time to the next spike from the reset state if no spike is received meanwhile);
- every neuron $j$ that receives the spike has its countdown replaced according to an *interaction random variable* $\eta_{i^*j}$;
- the initial countdowns are drawn from an *initialization random variable* $Y_0$, the vector of first spike times from the initial state with no interactions.

The *countdown hypotheses* require that the law of $Y_0$ is known and that, given the spike times and countdowns up to a spike, the joint law of the new countdowns at that spike (the reset variable $Y^{(i^*)}$ together with all the interaction variables $\eta_{i^*j}$) is a known function of the countdown state at the spike time, the same at every spike. A *linear boundary* is a level of the form $t \mapsto a + bt$. Here the *drifted Brownian motion* of neuron $i$ is $B^{(i)}_s = (I_e^{(i)} s + \sigma_i W_s)/\tau_i$, where $W$ is a standard Brownian motion. It starts at $0$ and has the same constant drift $I_e^{(i)}/\tau_i$ and noise coefficient $\sigma_i/\tau_i$ as the potential.

**Theorem.** Consider the countdown hypotheses above, and suppose that every neuron starts below the threshold and is reset below it, so that $V^{(i)}(0) < \theta$ and $V_r^{(i)} < \theta$ for every $i$. Then inhibitory networks of perfect integrate-and-fire neurons $\tau_i\,dV^{(i)} = I_e^{(i)}(t)\,dt + \sigma_i\,dW^{(i)}_t$, with jumps $V^{(j)} \mapsto V^{(j)} + w_{ij}$ at incoming spikes, with constant input $I_e^{(i)}$ (and constant threshold) satisfy these hypotheses, with reset and interaction variables given by first-passage times of Brownian motion to linear boundaries (the interaction variable adds to $X^{(j)}$ the first-passage time of the drifted Brownian motion $B^{(j)}$ to the level $|w_{ij}|$).

The condition on the starting and reset values and the joint form of the countdown hypotheses were added on this page. They are not attributed to the source. The first is needed because inhibition could bring forward the next spike of a neuron that is above the threshold, instead of delaying it.

## Proof sketch

Spikes are the only events that couple the neurons. Between spikes each potential evolves independently, and its future is summed up by the time at which it would reach the threshold.

Let neuron $j$ receive a jump $w_{ij} \le 0$. Compare its potential with the one it would have had without the jump, driven by the same Brownian increments and with no further spikes arriving. The two differ by exactly $w_{ij}$, so neuron $j$ cannot fire before its old countdown $X^{(j)}$ has run out, and at that moment its potential is exactly $|w_{ij}|$ below the threshold. That moment is a stopping time for the noise of neuron $j$, even if the noise of all other neurons is known in advance. By the strong Markov property, the extra delay after it is therefore a fresh first-passage time of $B^{(j)}$ to the level $|w_{ij}|$, independent of everything up to that moment and of the noise of the other neurons. The firing neuron starts again from its reset value $V_r^{(i)} < \theta$, so by the same argument its new countdown is a fresh first-passage time of $B^{(i)}$ to the level $\theta - V_r^{(i)}$.

Since the neurons have independent Brownian motions, the new countdowns are independent given the spike times and countdowns up to the spike, and their joint law depends only on the countdown state at the spike time. This gives the countdown hypotheses.

If the input is negative, a neuron may never reach the threshold, and its countdown is then infinite. Inhibition cannot make such a neuron fire, so its countdown stays infinite.

## Remarks

The source's claims beyond the statement above. Section 2.2, "Event-based simulations": the Markov chain provides an event-based simulation algorithm for inhibitory stochastic networks. Section 2.2.2: for leaky integrate-and-fire neurons, the reset and interaction laws are first-passage times of Ornstein–Uhlenbeck processes.

## Sources

- Jonathan D. Touboul and Olivier D. Faugeras, "A Markovian event-based framework for stochastic spiking neural networks", *Journal of Computational Neuroscience* 31 (2011), 485–507, <https://doi.org/10.1007/s10827-011-0327-y>. Preprint version: arXiv:0911.3462 (2009), Section 1 (definition of the countdown process), Section 2.2 ("Event-based simulations"), Section 2.2.1 and Section 2.2.2, <https://doi.org/10.48550/arXiv.0911.3462>.
