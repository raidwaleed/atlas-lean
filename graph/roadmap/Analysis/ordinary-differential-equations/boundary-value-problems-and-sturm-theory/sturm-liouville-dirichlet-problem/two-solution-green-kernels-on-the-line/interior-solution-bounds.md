# Uniform bounds for interior solutions and their quasi-derivatives

Let $I=(a,b)$, with $1/p,q,r$ real and locally integrable and $p,r>0$ almost everywhere. Fix $x_0\in I$ and $d_1,d_2\in\mathbb C$ independently of $z$. Let $u_z$ solve

$$
-(u_z^{[1]})'+qu_z=zru_z,\qquad (u_z,u_z^{[1]})(x_0)=(d_1,d_2),
$$

where $u_z$ and $u_z^{[1]}=pu_z'$ are taken in their locally absolutely continuous versions. At each $x\in I$ both values are entire functions of $z$. For every compact subinterval $[\alpha,\beta]\subset I$ there are constants $B,C\ge 0$, independent of $x$ and $z$, such that

$$
|u_z(x)|+|u_z^{[1]}(x)|\le C\exp(B\sqrt{|z|})
\qquad (\alpha\le x\le\beta,\ z\in\mathbb C).
$$

In particular the bound is uniform on compact sets of spectral parameters for each of the initial pairs $(1,0)$ and $(0,1)$.

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](../boundary-data-for-sturm-liouville-operators/sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Entire functions](../../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md)

## Proof depends on

- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Generalized Gronwall inequality](../../../existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)

## Expansion

Attach the compact-parameter convergence of the two-component Volterra series in the proof of Theorem 9.1 and the energy estimate of (2.14)–(2.18) on both sides of the initial point.

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=7), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1 and (2.1)–(2.4), p. 5; Theorem 2.7, (2.13)–(2.18), p. 7; interior data (10.1), p. 32. The extra coefficient and forcing are zero, $p>0$ almost everywhere and the initial angle is zero.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=231), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §9.1, Theorem 9.1, (9.8)–(9.9) and the series for the solution vector, pp. 218–219.
