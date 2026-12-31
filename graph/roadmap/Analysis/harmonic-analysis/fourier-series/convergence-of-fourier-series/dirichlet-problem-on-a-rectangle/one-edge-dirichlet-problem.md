# Dirichlet data on the open edges of a rectangle

Let $a,b$ be real numbers, in the main case both positive, and let

$$
R=\{(x,y)\in\mathbb R^2:0 < x < a,\ 0 < y < b\}.
$$

The four open edges of $R$ are

$$
\begin{aligned}
E_{\mathrm{bottom}}&=\{(x,0):0 < x < a\}, & E_{\mathrm{top}}&=\{(x,b):0 < x < a\},\\
E_{\mathrm{left}}&=\{(0,y):0 < y < b\}, & E_{\mathrm{right}}&=\{(a,y):0 < y < b\}.
\end{aligned}
$$

For each of these four edges $E_e$ let a function $g_e:E_e\to\mathbb R$ be given. A real function $u$ on $R$ together with the four open edges is called a solution with the data $g_e$, in the pointwise edge-value convention, when

- $u$ is [harmonic](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md) on $R$, that is, twice continuously differentiable on $R$ with $u_{xx}+u_{yy}=0$ at every point of $R$;
- $u(p)=g_e(p)$ for every point $p$ of $E_e$, for each of the four edges.

In particular, when $a\le0$ or $b\le0$, the set $R$ is empty and the first condition holds trivially; the conditions on those edges that are not empty remain.

See [One-edge Dirichlet problem on a rectangle](zero-data-on-three-open-edges.md) for the case of zero data on three edges.

## Remarks

No corner of the rectangle belongs to an open edge. The assigned values on an open edge are not required to be limits of interior values of $u$. This is not part of the definition.

## Sources

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, ed. 6, v6.11](https://www.jirka.org/diffyqs/diffyqs.pdf), §4.9, Eqs. (4.20)–(4.24), p. 259.
