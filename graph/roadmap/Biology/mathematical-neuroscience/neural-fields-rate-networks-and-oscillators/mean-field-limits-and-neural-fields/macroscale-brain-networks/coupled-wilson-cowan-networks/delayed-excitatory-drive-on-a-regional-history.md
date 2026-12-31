# Delayed excitatory drive on a regional history

In the refractory-free Wilson–Cowan connectome ($r_E=r_I=0$), let $N\ge 1$ be the number of
regions, $\kappa\ge 0$ the coupling strength and $C_{kj}\ge 0$ the weight from region $j$ to
region $k$. Assign each ordered pair a delay $\tau_{kj}>0$, for example $\tau_{kj}=d_{kj}/v$
for a path of length $d_{kj}>0$ and conduction speed $v>0$. Put $r=\max_{k,j}\tau_{kj}$.

A history $\psi=(E,I)$ is a continuous map from $[-r,0]$ to $\mathbb R^{2N}$, with excitatory
and inhibitory activities $E_j(s),I_j(s)$ for $1\le j\le N$. Use the norm

$$
\|\psi\|_\infty=\sup_{-r\le s\le 0}\max_{1\le j\le N}\max\{|E_j(s)|,|I_j(s)|\}.
$$

The delayed input to region $k$ is the excitatory drive

$$
D_k(\psi)=\kappa\sum_{j=1}^N C_{kj} E_j(-\tau_{kj}).
$$

For each $k$, this is a continuous linear functional. For any two histories $\psi,\chi$,

$$
|D_k(\psi)-D_k(\chi)|\le \kappa\left(\sum_{j=1}^N C_{kj}\right)\|\psi-\chi\|_\infty.
$$

On a constant history with value $(e,i)$, the drive equals the undelayed input
$\kappa\sum_{j=1}^N C_{kj}e_j$.

## Depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md): the coupling weights and the undelayed input.
- [Regional state](regional-state.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Supremum norm of a continuous map on a compact space](../../../../../../Analysis/banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md)

## Proof depends on

- [Pointwise bound by the uniform norm](../../../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/pointwise-bound-by-the-uniform-norm.md): evaluation at each edge's delay.

## Sources

The delayed drive is defined here using the coupling convention of the linked model.
The bound and the constant-history identity are derived here.
