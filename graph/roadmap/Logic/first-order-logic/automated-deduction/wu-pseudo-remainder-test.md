# Wu's pseudo-remainder test

Let $K$ be a field, let $d \ge 0$ and $r \ge 1$ be integers, and let $P = K[u_1, \dots, u_d, x_1, \dots, x_r]$ be a polynomial ring.

**Pseudo-remainders.** Let $x$ be one of the variables, and let $A$ be the polynomial ring over $K$ in the other variables, so that $P = A[x]$. Let $f \in A[x]$ have degree $m \ge 1$ in $x$, and let $I \in A$ be its leading coefficient. For $g \in A[x]$ the *pseudo-remainder* $\operatorname{prem}(g, f, x)$ is $g$ itself if $g = 0$ or if the degree $k$ of $g$ in $x$ is less than $m$. If $k \ge m$, it is the unique polynomial $R \in A[x]$ that is $0$ or of degree less than $m$ in $x$ and satisfies

$$I^{k - m + 1} g = q f + R$$

for some $q \in A[x]$.

**The test.** For $j = 1, \dots, r$ let $f_j \in K[u_1, \dots, u_d, x_1, \dots, x_j]$ be a polynomial of degree at least $1$ in $x_j$, and let $I_j \in K[u_1, \dots, u_d, x_1, \dots, x_{j-1}]$ be its leading coefficient as a polynomial in $x_j$, called its *initial*. For $g \in P$ put $R_r = g$ and

$$R_{j-1} = \operatorname{prem}(R_j, f_j, x_j) \qquad (j = r, r-1, \dots, 1).$$

Suppose that $R_0 = 0$. Then, for every field $L$ that contains $K$ and every point $a \in L^{d+r}$ with $f_j(a) = 0$ and $I_j(a) \ne 0$ for $j = 1, \dots, r$, one has $g(a) = 0$.

## Expansion

If $f_j(a) = 0$, the equation that defines the pseudo-remainder gives $I_j(a)^{s_j} R_j(a) = R_{j-1}(a)$ with an integer $s_j \ge 0$. As $R_0 = 0$ and no $I_j(a)$ is zero, one obtains $R_1(a) = 0$, then $R_2(a) = 0$, and so on up to $R_r(a) = g(a) = 0$. The pseudo-remainder exists by repeated cancellation of the leading term, and it is unique because $A$ is an integral domain. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chou's book for the theorem that a pseudo-remainder equal to zero proves the conclusion under the condition that the initials do not vanish, compare the statement with it, in particular the exponent in the definition of the pseudo-remainder and the ground field, and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Division algorithm for multivariate polynomials](../../../RingTheory/ideals-and-constructions/gr-bner-bases/division-algorithm.md)

## Sources

- W.-T. Wu, "On the decision problem and the mechanization of theorem-proving in elementary geometry", *Scientia Sinica* 21 (1978), 159–172 (not read; unverified).
- S.-C. Chou, *Mechanical Geometry Theorem Proving*, Reidel, 1988 (not read; unverified).
