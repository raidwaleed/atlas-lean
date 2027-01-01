# Eigenmode relaxation of the connectome network diffusion model

The Raj–Abdelnour network diffusion ODE driven by the normalized connectome Laplacian has an exact spectral solution in which each non-stationary structural eigenmode decays exponentially at rate proportional to its eigenvalue. The coefficient of the $k$-th eigenvector is multiplied by $e^{-\beta\lambda_k t}$, where $\lambda_k$ is its eigenvalue.

**Theorem.** Let a structural connectome have $N \ge 2$ regions, symmetric weights $W_{ij} \ge 0$ with $W_{ii} = 0$ and strengths $d_i = \sum_j W_{ij} > 0$, and let the graph of its positive weights be connected. Let $\mathcal{L} = D^{-1/2}(D - W)D^{-1/2}$ with $D = \operatorname{diag}(d_i)$ be its [symmetric normalized Laplacian](connectome-normalized-laplacian-multiplicity-and-bipartiteness.md), and let $u_1, \dots, u_N$ be an orthonormal basis of $\mathbb{R}^N$ with $\mathcal{L}u_k = \lambda_k u_k$ and $\lambda_1 \le \lambda_2 \le \dots \le \lambda_N$. Then

$$0 = \lambda_1 < \lambda_2 \le \dots \le \lambda_N \le 2 .$$

Let $\beta > 0$ be a diffusivity constant. For any initial regional activity or pathology vector $x_0 \in \mathbb{R}^N$, the *connectome network diffusion equation*

$$
\frac{dx}{dt} = -\beta\, \mathcal{L} x(t), \qquad x(0) = x_0
$$

has exactly one solution on $[0, \infty)$, where the derivative at $t = 0$ is the one from the right. For $t \ge 0$ it is

$$
x(t) = e^{-\beta t \mathcal{L}} x_0 = (u_1^\top x_0)\, u_1 + \sum_{k=2}^N e^{-\beta \lambda_k t}\, (u_k^\top x_0)\, u_k.
$$

## Proof sketch

(outline; not compared with the source's proof)

Because $\mathcal{L}$ is real symmetric with orthonormal eigenvectors $u_k$, the modal coordinates $c_k(t) = u_k^\top x(t)$ decouple into independent scalar ODEs $\dot{c}_k = -\beta\lambda_k c_k$ with solutions $c_k(t) = e^{-\beta\lambda_k t} c_k(0)$.

## Sources

- A. Raj, A. Kuceyeski, and M. Weiner, "A network diffusion model of disease progression in dementia," *Neuron* 73(6) (2012), 1204–1215, Eqs. 2–5. <https://doi.org/10.1016/j.neuron.2011.12.040> (not read; unverified).
- F. Abdelnour, H. U. Voss, and A. Raj, "Network diffusion accurately models the relationship between structural and functional brain connectivity networks," *NeuroImage* 90 (2014), 335–347, §2.4, Eqs. 4–5. <https://doi.org/10.1016/j.neuroimage.2013.12.039> (not read; unverified).
