# Fixed point of an autonomous vector field

Let $n\ge0$ be an integer, let $M\subseteq\mathbb R^n$, and let $f:\mathbb R^n\to\mathbb R^n$ be a map, of which only the values on $M$ matter. A point $p\in M$ is called a **fixed point** of the vector field $f$ on $M$, or an **equilibrium**, when $f(p)=0$.

See [Regular point of an autonomous vector field](regular-point-of-an-autonomous-vector-field.md) for the points of $M$ that are not fixed.

## Remarks

The definition asks neither that $M$ is open nor that $f$ is continuously differentiable on $M$. A point $p\in M$ is fixed if and only if the constant curve $u(t)=p$, $t\in\mathbb R$, solves $u'=f(u)$. This is not part of the definition.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, author’s preliminary version, §6.2, p. 190 (definition preceding Lemma 6.2).
