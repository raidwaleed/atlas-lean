# Reflection of primitive Dirichlet zeros with multiplicity

Let $q>1$ be an integer and $\chi$ a primitive complex Dirichlet character modulo $q$.
If $L(\rho,\chi)=0$ and $0<\operatorname{Re}\rho<1$, then $1-\overline\rho$ is also a zero in
this strip **for the same character**, and

$$
\operatorname{ord}_{1-\overline\rho} L(\cdot,\chi)
=\operatorname{ord}_{\rho} L(\cdot,\chi).
$$

Here the orders are analytic orders of vanishing. In coordinates, the reflection is
$\beta+i\gamma\mapsto(1-\beta)+i\gamma$ for $\beta,\gamma\in\mathbb R$.
Points with $\beta=1/2$ are fixed.

## Sources

- A. R. Booker, *Artin’s conjecture, Turing’s method and the Riemann hypothesis*, Experimental Mathematics 15 (2006), [arXiv:math/0507502v1](https://arxiv.org/abs/math/0507502v1), (1.2)–(1.3) and the pairing of zeros in the proof of Theorem 4.5 between (4.46) and (4.47).
- M. A. Bennett, G. Martin, K. O’Bryant and A. Rechnitzer, *Counting Zeros of Dirichlet L-Functions*, Mathematics of Computation 90 (2021), [arXiv:2005.02989v1](https://arxiv.org/abs/2005.02989v1), (1.2) and the multiset conjugation following it, and §2, (2.1) for the functional equation with $\overline\chi$.
- Anthropic, *Zeta23*, [SeamL.lean, `L_mult_reflect` and `L_reflect_zero`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/ThmE/SeamL.lean#L274-L318).
