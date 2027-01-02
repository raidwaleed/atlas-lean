# Interior initial data for the Sturm–Liouville equation

On an open interval $I=(a,b)$ let $1/p,q,r$ be real and locally integrable, with $p,r>0$ almost everywhere. Fix $x_0\in I$ and $z,\alpha,\beta\in\mathbb C$. There is a unique solution of

$$
-(u^{[1]})'+qu=zru,\qquad u(x_0)=\alpha,\qquad u^{[1]}(x_0)=\beta.
$$

Here $u$ and its quasi-derivative $u^{[1]}$ are locally absolutely continuous on $I$; both the equation and $u^{[1]}=pu'$ hold almost everywhere. For real $z,\alpha,\beta$ the solution is real. The interior fundamental pair $c(z,\cdot),s(z,\cdot)$ is defined by the respective data $(1,0)$ and $(0,1)$.

## Depends on

- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use $L^1$ on compact subintervals for the coefficients.

## Proof depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integral equation in the proof of Theorem 9.1 uses the two components $u,u^{[1]}$.

## Expansion

Attach the Volterra iteration estimate on either side of $x_0$ and the verification that the Neumann series gives the unique solution. Teschl asks the reader to verify the series step on p. 219.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §2.7, (2.117), p. 95; §9.1, (9.1)–(9.3) and Theorem 9.1, (9.8)–(9.9) with zero forcing, pp. 217–219; §9.6, (9.97)–(9.98), p. 245.
- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=5), Opuscula Math. 33 (2013), 467–563, authors' PDF, (1.4), p. 2, Hypothesis 2.1, (2.1)–(2.4) and Theorem 2.2, p. 5, including reality. Here their coefficient $s$ and forcing $g$ vanish and $p>0$ almost everywhere.
