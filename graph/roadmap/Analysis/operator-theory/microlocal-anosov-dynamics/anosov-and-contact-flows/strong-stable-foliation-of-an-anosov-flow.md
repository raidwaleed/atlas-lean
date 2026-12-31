# The strong stable foliation of an Anosov flow

Let $\varphi_t$ be a smooth [Anosov flow](anosov-flow-and-hyperbolic-splitting.md) on a closed Riemannian manifold $M$ with distance $d$, with the splitting $TM=E_0\oplus E_s\oplus E_u$ and the constants $C$ and $\theta$. For $x\in M$ let

$$
W^s(x)=\bigl\{y\in M:\ \text{there are }c,\lambda>0\text{ with }d(\varphi_tx,\varphi_ty)\le c\,e^{-\lambda t}\text{ for all }t\ge0\bigr\}.
$$

1. For every $\lambda$ with $0<\lambda<\theta$ the set $W^s(x)$ consists of the $y$ with $\sup_{t\ge0}e^{\lambda t}d(\varphi_tx,\varphi_ty)<\infty$. With the [plaques](local-strong-stable-plaques-of-an-anosov-flow.md) $P(\cdot)$ for this $\lambda$ it is the union of the sets $\varphi_{-t}(P(\varphi_tx))$ for $t\ge0$.
2. The sets $W^s(x)$ are the leaves of a [continuous foliation of $M$ with smooth leaves](continuous-foliation-with-smooth-leaves.md), and $T_yW^s(x)=E_s(y)$ for $y\in W^s(x)$.
3. $\varphi_t(W^s(x))=W^s(\varphi_tx)$ for all $t\in\mathbb R$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)
- [Continuous foliation with smooth leaves](continuous-foliation-with-smooth-leaves.md)
- [Local strong stable plaques of an Anosov flow](local-strong-stable-plaques-of-an-anosov-flow.md)

## Proof depends on

- [Compatible families of plaques form a foliation](compatible-plaques-form-a-foliation.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- C. Liverani, [*On contact Anosov flows*](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n3-p06.pdf), Ann. of Math. (2) 159 (2004), no. 3, 1275–1312, Appendix A, p. 1299 (not read; unverified): background, for the integral manifolds of the splitting.
- The statement in this form and its proof are derived here.
