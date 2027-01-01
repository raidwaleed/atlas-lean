# Contact forms with the same kernels differ by a nowhere-vanishing function

Let $M$ be a Hausdorff smooth manifold, possibly with boundary or corners, of odd dimension $2n+1$ ($n \ge 0$). Let $\alpha$ be a [contact form](../contact-form.md) on $M$, that is, a [smooth one-form](../../../weinstein-conjecture/one-form.md) such that $\alpha \wedge (d\alpha)^n$ is nonzero at every point, and let $\beta$ be a smooth one-form on $M$. Then $\beta$ is a contact form with $\ker \beta_x = \ker \alpha_x$ for every $x \in M$ if and only if $\beta = f\alpha$ for a smooth nowhere-vanishing function $f : M \to \mathbb R \setminus \{0\}$.

So a contact form $\alpha$ with $\xi = \ker \alpha$ on all of $M$, for a [co-orientable contact structure](co-orientable-contact-structure.md) $\xi$, is unique up to multiplication by such a function.

## Proof sketch

The proof uses the [exterior derivative of a one-form](../../../weinstein-conjecture/is-exterior-derivative.md). If $\beta = f\alpha$, then $d\beta = df \wedge \alpha + f\,d\alpha$. As $\alpha \wedge \alpha = 0$, this gives $\beta \wedge (d\beta)^n = f^{n+1}\,\alpha \wedge (d\alpha)^n$, which is nonzero at every point, and the kernels agree.

Conversely, $\alpha_x$ and $\beta_x$ are nonzero covectors with the same kernel, so $\beta_x = f(x)\,\alpha_x$ for exactly one number $f(x) \neq 0$. Near a given point there is a smooth vector field $X$ with $\alpha(X) \neq 0$, and there $f = \beta(X)/\alpha(X)$ is smooth.

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Chapter 1, §1.1 (Contact structures, contact forms, and contactomorphisms).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Contact manifolds).
- H. Geiges, Contact manifold – definition, *Bulletin of the Manifold Atlas* (2013), §1 (Definition).

The sources are cited for the uniqueness of the form; the converse is proved in the sketch above.
