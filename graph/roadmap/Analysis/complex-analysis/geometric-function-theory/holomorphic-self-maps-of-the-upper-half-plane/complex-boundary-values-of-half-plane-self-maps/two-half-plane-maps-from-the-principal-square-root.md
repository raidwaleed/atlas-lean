# Two half-plane maps from the principal square root

Let $F:\mathbb C_+\to\mathbb C_+$ be holomorphic, where $\mathbb C_+=\{z:\operatorname{Im}z>0\}$. Take $G(z)=\exp(\tfrac12\operatorname{Log}F(z))$ with the principal logarithm. Both $G$ and $iG$ are holomorphic maps from $\mathbb C_+$ to itself. Indeed, $G$ takes values in the open first quadrant: its argument is half the argument of $F$, hence strictly between $0$ and $\pi/2$.

## Remarks

Holomorphic means [complex differentiable](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) at every point of the open domain.

## Proof sketch

The [principal logarithm is holomorphic on the slit plane](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the upper half-plane does not meet the cut, so the branch of the logarithm is single-valued throughout the image and its imaginary part is in $(0,\pi)$.

[Exponentiation](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) after halving the logarithm is holomorphic. The first-quadrant condition gives both $\operatorname{Im} G>0$ and $\operatorname{Im}(iG)=\operatorname{Re}G>0$.

Use the [chain rule](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): compose $F$ with the principal logarithm, multiplication by $1/2$, and the exponential; multiplication by $i$ preserves holomorphy as well.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=139), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, strict upper-half-plane convention on p. 119, standard logarithm and square-root branches in the example on p. 120, and the first-quadrant construction in the proof of Corollary 3.29 on p. 127.
