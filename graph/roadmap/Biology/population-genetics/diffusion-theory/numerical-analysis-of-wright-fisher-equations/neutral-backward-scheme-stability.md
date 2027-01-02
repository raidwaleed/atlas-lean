# Sharp stability of the neutral Wright–Fisher Dirichlet scheme

Let $n\ge 2$ be an integer, $h=1/n$ and $x_i=ih$ for $0\le i\le n$. For real boundary values $a,b$ and interior data $d=(d_1,\ldots,d_{n-1})\in\mathbb R^{n-1}$, consider

$$
U_0=a,\qquad U_n=b,\qquad
\frac{i(n-i)}2(2U_i-U_{i-1}-U_{i+1})=d_i\quad(1\le i<n).
$$

The unique solution $U\in\mathbb R^{n+1}$ is

$$
U_i=(1-x_i)a+x_i b+h\sum_{j=1}^{n-1}G(x_i,x_j)d_j\quad(0\le i\le n),
$$

where the neutral Green function for $0\le p\le 1$ and $0<y<1$ is

$$
G(p,y)=\begin{cases}2(1-p)/(1-y)&y\le p,\\2p/y&y>p.\end{cases}
$$

With $\|U\|_\infty=\max_{0\le i\le n}|U_i|$ and $\|d\|_{1,h}=h\sum_{j=1}^{n-1}|d_j|$, one has

$$
\|U\|_\infty\le \max\{|a|,|b|\}+2\|d\|_{1,h}.
$$

For each $n$, the constant $2$ is optimal. With $a=b=0$ and $d\ne 0$, equality holds exactly when $d$ has a single nonzero entry.

## Depends on

- [Neutral Wright–Fisher Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md)

## Proof depends on

- [Neutral Wright–Fisher Green's function](../sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md), for $G(\cdot,y)$ continuous and affine on $[0,y]$ and on $[y,1]$, with $G(0,y)=G(1,y)=0$, $G(y,y)=2$ and slopes $2/y$ and $-2/(1-y)$.
- The weighted stencil $V\mapsto\bigl(\tfrac{i(n-i)}2(2V_i-V_{i-1}-V_{i+1})\bigr)_{1\le i<n}$ is linear, and applied to the column $\bigl(hG(x_i,x_j)\bigr)_{0\le i\le n}$ it gives the $j$-th coordinate vector, so the superposition $\sum_jd_j\,hG(\cdot,x_j)$ has right-hand side $d$ and zero boundary values (plain text); an affine sequence has vanishing second differences, and a sequence with vanishing second differences is affine, so with zero boundary values it vanishes (plain text).
- [Convex combination is bounded by the larger modulus](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/upwind-advection-of-a-traveling-wave-and-its-nod/abs-convex-combination-le.md), for $|(1-x_i)a+x_ib|\le\max\{|a|,|b|\}$.
- The triangle inequality, the attainment of the maximum of $|U_i|$ over the finite grid at some index, and a sum of nonnegative terms vanishing only when every term does; in the equality case these are combined with $G(x_i,x_j)=2$ only for $i=j$ (plain text; Mathlib, `Finset.abs_sum_le_sum_abs`, `Finset.exists_mem_eq_sup'`, `Finset.sum_eq_zero_iff_of_nonneg`).

## Sources

The discrete representation and sharp stability estimate are derived here. The normalization of $G$ is that of `MathlibExt.Biology.PopulationGenetics.Diffusion.neutralGreen`.

## Expansion

- Formalize the statement.
