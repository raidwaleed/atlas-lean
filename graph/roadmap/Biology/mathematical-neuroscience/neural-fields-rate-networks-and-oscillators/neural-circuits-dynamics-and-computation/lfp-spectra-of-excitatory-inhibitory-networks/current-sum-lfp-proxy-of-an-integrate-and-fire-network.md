# Current-sum LFP proxy of an integrate-and-fire network

Consider a network of finitely many leaky integrate-and-fire neurons. Each neuron is a pyramidal cell (excitatory) or an interneuron (inhibitory), and for each neuron the set of its presynaptic neurons is given.

For each neuron let a finite set of spike times and a finite set of external spike times be given. The AMPA-type (excitatory) current $I_{A,k}$ and the GABA-type (inhibitory) current $I_{G,k}$ of neuron $k$ are sums of pulses. Each presynaptic spike at time $t^*$ adds to the current of the corresponding type, AMPA if the presynaptic neuron is a pyramidal cell and GABA if it is an interneuron, a [difference-of-exponentials pulse](../../../part-01/learning-connectivity-and-behaviour/synaptic-dynamics-and-plasticity/conductance-based-synapses/biexp-kernel.md)

$$J\,\frac{\tau_m}{\tau_d - \tau_r}\Bigl(e^{-(t - t^* - \tau_L)/\tau_d} - e^{-(t - t^* - \tau_L)/\tau_r}\Bigr)\,\mathbf 1\{t \ge t^* + \tau_L\},$$

with latency $\tau_L$, rise and decay times $0 < \tau_r < \tau_d$ that depend on the synapse type (AMPA or GABA) and on the receiving population, and efficacy $J \ge 0$ depending on the pre- and postsynaptic populations. Each external spike adds such a pulse to the AMPA current, with an efficacy $J \ge 0$ that depends on the receiving population. Here the membrane time constant $\tau_m > 0$ depends on the population of the receiving neuron. The simulated LFP is the sum of the absolute synaptic currents onto pyramidal cells,

$$\mathrm{LFP}(t) \;=\; \sum_{k \in \text{pyramidal}} \bigl(|I_{A,k}(t)| + |I_{G,k}(t)|\bigr).$$

## Remarks

The source's claims beyond the statement above. The network of the source has $N = 5000$ neurons, $80\%$ excitatory (pyramidal) and $20\%$ inhibitory (interneurons), with each directed pair connected independently with probability $0.2$. Outside its refractory periods the membrane potential of neuron $k$ (resting potential $0$) obeys

$$\tau_m \frac{dV_k}{dt} \;=\; -V_k + I_{A,k}(t) - I_{G,k}(t),$$

where $I_{A,k} \ge 0$ and $I_{G,k} \ge 0$ are the magnitudes of the synaptic currents, and $\tau_m = 20$ ms for pyramidal cells and $10$ ms for interneurons. When $V_k$ reaches $V_{\mathrm{thr}} = 18$ mV, the neuron spikes, is reset to $V_{\mathrm{res}} = 11$ mV, and is refractory for $2$ ms (pyramidal) or $1$ ms (interneuron). The latency is $\tau_L = 1$ ms. External input arrives as Poisson spike trains through AMPA synapses, with a common time-varying rate.

The LFP is defined in this way because pyramidal dendrites form an approximately open-field dipole, with excitatory currents entering apically and inhibitory currents leaving basally.

Each pulse is the impulse response of the linear cascade $\tau_r \dot x = -x + \tau_m J\sum\delta(t - t^* - \tau_L)$, $\tau_d \dot I = -I + x$, which is why the currents can be integrated with two auxiliary variables per synapse type; the normalization written here gives each pulse area $\tau_m J$.

Strong recurrent inhibition puts the network in an inhibition-dominated regime: single neurons fire irregularly at low rates, while the population shows oscillations. Delayed interactions among interneurons favour high (gamma) frequencies, and excitatory–inhibitory loops favour lower ones, with frequency set by delays, synaptic time constants and the balance of excitation and inhibition. Driven by thalamic activity recorded during natural movies, the LFP proxy reproduced both the power spectrum and the frequency-resolved stimulus information of primary visual cortex LFPs, whereas the network-averaged membrane potential decayed too fast at high frequencies.

For infinite spike trains, which Poisson input over unbounded time can give, the currents are read as the same sums over all spikes, at the times at which these sums are finite. Spikes after time $t - \tau_L$ contribute $0$ at time $t$. So if only finitely many spikes come before each time, $\mathrm{LFP}(t)$ is the value of the definition for the spikes up to $t - \tau_L$.

## Sources

- A. Mazzoni, S. Panzeri, N. K. Logothetis, N. Brunel, "Encoding of naturalistic stimuli by local field potential spectra in networks of excitatory and inhibitory neurons", *PLoS Computational Biology* 4(12) (2008) e1000239, Methods, network model (Equations 1–5, Tables 2–3) and "Generation of Simulated Local Field Potentials", <https://doi.org/10.1371/journal.pcbi.1000239> (PMC2585056).
