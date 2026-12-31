# Soundness of interval bound propagation

Interval bound propagation soundly encloses the exact reachable set of every layer.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network with affine maps $z^{(\ell)} = W_\ell x^{(\ell-1)} + b_\ell$, where $x^{(0)}$ is the input, and one nondecreasing activation $\phi : \mathbb{R} \to \mathbb{R}$ applied entrywise, $x^{(\ell)} = \phi(z^{(\ell)})$ for $1 \le \ell \le L - 1$; the last layer is affine, with output $z^{(L)}$. Let $[l^{(\ell)}, u^{(\ell)}]$ and $[\underline{z}^{(\ell)}, \overline{z}^{(\ell)}]$ be produced by [interval bound propagation](interval-bound-propagation-for-affine-and-monotone-layers.md) from an input box $[l^{(0)}, u^{(0)}]$ ($l^{(0)} \le u^{(0)}$).

1. **Layerwise soundness.** For every $x \in [l^{(0)}, u^{(0)}]$ and every $\ell \in \{1, \dots, L\}$, $\underline{z}^{(\ell)} \le z^{(\ell)}(x) \le \overline{z}^{(\ell)}$ coordinatewise, and $l^{(\ell)} \le x^{(\ell)}(x) \le u^{(\ell)}$ for $1 \le \ell \le L - 1$.

**Proof.** Soundness follows by induction on $\ell$: if $l^{(\ell-1)} \le x^{(\ell-1)} \le u^{(\ell-1)}$, then $W_\ell^+ l^{(\ell-1)} + W_\ell^- u^{(\ell-1)} \le W_\ell x^{(\ell-1)} \le W_\ell^+ u^{(\ell-1)} + W_\ell^- l^{(\ell-1)}$, and monotonicity of $\phi$ preserves inequalities.

## Sources

- M. Mirman, T. Gehr, and M. Vechev, *Differentiable abstract interpretation for provably robust neural networks*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 3578–3586, Section 3. <https://proceedings.mlr.press/v80/mirman18b.html>
- S. Gowal, K. Dvijotham, R. Stanforth, R. Bunel, C. Qin, J. Uesato, R. Arandjelovic, T. Mann, and P. Kohli, *Scalable verified training for provably robust image classification*, ICCV 2019, 4842–4851, Section 3. <https://doi.org/10.1109/ICCV.2019.00494>
