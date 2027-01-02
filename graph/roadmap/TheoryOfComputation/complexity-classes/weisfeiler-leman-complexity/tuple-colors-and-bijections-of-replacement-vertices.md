# Equal tuple colors at the next round are given by a bijection of replacement vertices

Let $k\ge1$ and let $G$ and $H$ be [finite simple graphs](graph.md) with vertex sets $V(G)$ and $V(H)$. For a $k$-tuple $v$ of vertices of one of them let $c_r(v)$ be its [round-$r$ Weisfeiler–Leman color](tuple-color-2.md). Write $v[i/z]$ for the tuple $v$ with its $i$-th entry replaced by $z$. A tuple $v$ of $G$ is always colored in $G$, and a tuple $w$ of $H$ in $H$; the two graphs may have the same vertex set.

1. Let $r\ge0$, $v\in V(G)^k$ and $w\in V(H)^k$. Then $c_{r+1}(v)=c_{r+1}(w)$ if and only if $c_r(v)=c_r(w)$ and there is a bijection $f:V(G)\to V(H)$ with

    $$
    c_r(v[i/z])=c_r(w[i/f(z)])\qquad\text{for all }z\in V(G)\text{ and }1\le i\le k .
    $$

2. If $c_r(v)=c_r(w)$ and $\pi$ is a permutation of $\{1,\dots,k\}$, then the tuples $(v_{\pi(1)},\dots,v_{\pi(k)})$ and $(w_{\pi(1)},\dots,w_{\pi(k)})$ have the same round-$r$ color.

The same holds for two tuples of the same graph.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [`k`-dimensional Weisfeiler–Leman tuple coloring](tuple-color-2.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
