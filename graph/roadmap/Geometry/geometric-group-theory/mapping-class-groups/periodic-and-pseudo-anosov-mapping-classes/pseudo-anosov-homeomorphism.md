# Pseudo-Anosov homeomorphisms

Let $S=S_{g,n}$ be a connected oriented surface of genus $g$ with $n$ punctures, no boundary and $2-2g-n<0$, and let $\bar S$ be the closed surface in which the punctures are filled in by $n$ marked points.

For an integer $p\ge1$ the *standard pair with $p$ prongs* at $0\in\mathbb C$ consists of the horizontal and the vertical foliation of the quadratic differential $z^{p-2}dz^2$ on a punctured disc about $0$, with the transverse measures $|\operatorname{Im}(z^{p/2-1}dz)|$ and $|\operatorname{Re}(z^{p/2-1}dz)|$. For odd $p$ take either local branch of $z^{p/2-1}$. The other branch changes the sign of $z^{p/2-1}dz$, and this changes neither the foliations nor the absolute values. For $p=2$ the pair consists of the horizontal lines with $|dy|$ and the vertical lines with $|dx|$, and it extends over $0$.

A *transverse pair of singular measured foliations* $(\mathcal F,\mu)$, $(\mathcal F',\mu')$ on $S$ is given by a finite set $\Sigma\subset\bar S$ that contains the marked points, and by two foliations with transverse measures on $\bar S\setminus\Sigma$, with these local forms:

- Every point $x\in\bar S\setminus\Sigma$, a *regular point*, has a neighborhood with a chart that maps the pair to the horizontal lines with $|dy|$ and the vertical lines with $|dx|$. Put $p_x=2$.
- Every point $x\in\Sigma$ has a neighborhood $U$ with $U\cap\Sigma=\{x\}$ and a chart that maps $x$ to $0$ and the pair on $U\setminus\{x\}$ to the standard pair with $p_x$ prongs. Here $p_x\ge3$ if $x$ is a point of $S$, a *singular point*, and $p_x\ge1$ if $x$ is a marked point.

A homeomorphism $\phi$ of $S$ maps a measured foliation $(\mathcal F,\mu)$ to $(\phi(\mathcal F),\phi_*\mu)$ with $\phi_*\mu(\alpha)=\mu(\phi^{-1}(\alpha))$ for arcs $\alpha$.

An orientation-preserving homeomorphism $\phi$ of $S$ is *pseudo-Anosov* if there are a transverse pair of singular measured foliations $(\mathcal F^u,\mu_u)$, $(\mathcal F^s,\mu_s)$ on $S$ and a real number $\lambda>1$, the *stretch factor*, with

$$
\phi(\mathcal F^u,\mu_u)=(\mathcal F^u,\lambda\mu_u),\qquad \phi(\mathcal F^s,\mu_s)=(\mathcal F^s,\lambda^{-1}\mu_s).
$$

A mapping class is pseudo-Anosov if it has a pseudo-Anosov representative.

## Depends on

- [Mapping class group of an orientable surface](../mapping-class-group-of-a-surface.md)

## Proof depends on

None.

## Expansion

Compare the conventions for the prongs at punctures and for the direction of the two measures with the cited places.

## Sources

- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012, in the numbering of the authors' version 5.0, §§13.1–13.3, pp. 387–398 (not read; unverified), for the notions; the form with standard pairs is chosen here.
