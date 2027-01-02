# Contact forms with the same co-orientation differ by a positive function

Let $M$ be a Hausdorff smooth manifold, possibly with boundary or corners, of odd dimension $2n+1$ ($n \ge 0$). A [contact form](../contact-form.md) $\alpha$ on $M$, that is, a [smooth one-form](../../../weinstein-conjecture/one-form.md) such that $\alpha \wedge (d\alpha)^n$ is nonzero at every point, fixes a *co-orientation* of the contact structure $\xi = \ker \alpha$: a tangent vector $v$ at $x$ is positive when $\alpha_x(v) > 0$. Two contact forms $\alpha$ and $\beta$ with the same kernels define the same co-orientation when $\alpha_x(v) > 0$ holds exactly when $\beta_x(v) > 0$ does, for every $x \in M$ and $v \in T_xM$. With a fixed co-orientation, $\xi$ is **co-oriented**.

Let $\alpha$ be a contact form on $M$, and let $\beta$ be a smooth one-form on $M$. Then $\beta$ is a contact form with $\ker \beta_x = \ker \alpha_x$ for every $x \in M$ that defines the same co-orientation as $\alpha$ if and only if $\beta = f\alpha$ for a smooth positive function $f : M \to (0, \infty)$.

So once a co-orientation of $\xi$ has been fixed, a contact form that defines $\xi$ and this co-orientation is determined up to multiplication by such a function.

## Proof sketch

The proof uses the theorem on [contact forms with the same kernels](contact-forms-with-the-same-kernels.md): $\beta$ is a contact form with the kernels of $\alpha$ exactly when $\beta = f\alpha$ for a smooth nowhere-vanishing function $f$. If $f > 0$, then $\alpha_x(v)$ and $\beta_x(v)$ have the same sign. If $f(x) < 0$ at some $x$, choose $v$ with $\alpha_x(v) > 0$, which exists since $\alpha_x \neq 0$; then $\beta_x(v) < 0$, and the co-orientations differ.

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Chapter 1, §1.1 (Contact structures, contact forms, and contactomorphisms).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Contact manifolds).
- H. Geiges, Contact manifold – definition, *Bulletin of the Manifold Atlas* (2013), §1 (Definition).

The sources are cited for the uniqueness of the form; the converse is proved in the sketch above.
