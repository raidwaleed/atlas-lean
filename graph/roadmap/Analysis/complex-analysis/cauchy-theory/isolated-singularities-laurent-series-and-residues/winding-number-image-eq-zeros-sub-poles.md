# Variation of the argument on a Jordan contour

Let $\Gamma$ be a positively oriented,
piecewise $C^1$ Jordan curve in $\mathbb C$, and let $D$ be its bounded complementary component.
Suppose $f$ is meromorphic on an open neighbourhood of $D\cup\Gamma$ and is holomorphic and
nonzero on $\Gamma$. Write $Z$ and $P$ for the numbers of zeros and poles in $D$, counted with
multiplicity. The winding number of $f\circ\Gamma$ about $0$ is $Z-P$. It equals both
$\frac{1}{2\pi i}\oint_\Gamma f'(z)/f(z)\,dz$ and $\frac{\theta(1)-\theta(0)}{2\pi}$ for a
continuous argument $\theta$ along $f\circ\Gamma$ on $[0,1]$. Traversing the contour in reverse
gives $P-Z$ instead.

## Remarks

The source's claims beyond the statement above. If $a$ is a pole of order $m$ of $f$, then $f'/f$ has a simple pole at $a$ with residue $-m$ (stated without proof in Åström and Murray, 2018, §10.2, proof of Theorem 10.3, p. 10-13).

## Related topics

- [Argument principle for a simple closed curve](argument-principle/argument-principle.md): the integral and the zero and pole count.
- [Change of logarithm along a closed path](argument-principle/change-of-logarithm-on-a-closed-path.md): the integral and the change of a continuous argument, without a simplicity assumption.
- [Winding number under reversal](../winding-numbers-of-closed-piecewise-c1-paths/winding-number-symm.md)

## Informally uses

- [Simple poles of the logarithmic derivative](argument-principle/simple-poles-of-the-logarithmic-derivative.md)
- [Residue of a holomorphically weighted logarithmic derivative](argument-principle/weights-and-signed-winding/residue-of-a-weighted-logarithmic-derivative.md): the case of weight $1$.

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021, [electronic edition v3.0i](https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf), §10.2, Theorem 10.3, p. 10-12.
- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021, [electronic edition v3.0i](https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf), §10.2, proof of Theorem 10.3, p. 10-13 (local calculation at a zero and the signed contribution from the poles).
