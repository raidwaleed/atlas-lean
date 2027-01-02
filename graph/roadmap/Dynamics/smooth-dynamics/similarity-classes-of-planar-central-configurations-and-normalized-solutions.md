# Similarity classes of planar central configurations and normalized solutions

Fix an integer $n\ge2$ and positive real masses $m_1,\ldots,m_n$. Call a tuple $(q_1,\ldots,q_n)$ of distinct points of $\mathbb R^2$ a *planar central configuration* if, with $c=(\sum_im_iq_i)/(\sum_im_i)$, some real $\lambda>0$ satisfies

$$
\lambda(q_i-c)=\sum_{j\ne i}\frac{m_j}{\lVert q_i-q_j\rVert^3}(q_i-q_j)\qquad(1\le i\le n),
$$

and call two such tuples *similar* if one is obtained from the other by a common translation, rotation and positive change of scale, keeping the labels fixed (reflections are not allowed).

Then every [normalized planar central configuration](normalized-planar-central-configuration.md) is a planar central configuration, and every similarity class contains exactly two normalized ones, $q$ and $-q=(-q_1,\ldots,-q_n)$. In particular, for fixed masses there are finitely many similarity classes if and only if there are finitely many normalized planar central configurations.

## Depends on

- [Normalized planar central configuration](normalized-planar-central-configuration.md)

## Proof depends on

- [A normalized planar central configuration has center of mass at the origin](zero-center-of-mass-for-normalized-central-configurations.md): so a normalized configuration is a planar central configuration with $c=0$ and $\lambda=1$.
- Behaviour of the equations under similarities: for the similarity $\sigma(p)=sRp+v$ with $s>0$, $R$ a rotation and $v\in\mathbb R^2$, the centre of mass transforms affinely, $c(\sigma q)=sR\,c(q)+v$, as the weights $m_i/\sum_jm_j$ sum to $1$; so $\sigma q_i-c(\sigma q)=sR(q_i-c(q))$, while the right side is multiplied by $s^{-2}$ and rotated by $R$, so a configuration with multiplier $\lambda$ becomes one with multiplier $\lambda s^{-3}$ (plain text).
- Uniqueness of the multiplier: the points are distinct and $n\ge2$, so some $q_i\ne c$; its equation $\lambda(q_i-c)=\ldots$ determines $\lambda$. Hence two normalized configurations related by $\sigma$ have $1=s^{-3}$, so $s=1$, and $v=0$ as both centres of mass are $0$ (plain text).
- Existence of the rotations: for a nonzero vector $w=q_2-q_1$, the rotation by the angle from $w$ to $(1,0)$ takes $w$ to $\lVert w\rVert(1,0)$, and composing with the rotation by $\pi$ takes it to $\lVert w\rVert(-1,0)$; conversely a rotation mapping the nonzero horizontal vector $w$ to a horizontal vector is the identity or the rotation by $\pi$, as rotations preserve length and $\pm(1,0)$ are the only horizontal unit vectors (plain text).
- Finiteness equivalence: the map sending a normalized configuration to its similarity class is onto the set of classes and each fibre has exactly two elements, so the set of normalized configurations is finite exactly when the set of classes is, a finite set having finite image and a set with finite fibres over a finite set being finite (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
