# Strict stability test at a corner of the square with a positive Jacobian

Let $T$ map the square $[0,1]^2$ into itself and fix one of its corners $z$.
Suppose that there is a real $2\times 2$ matrix $D$ with

$$T(x)=z+D(x-z)+o(|x-z|)\qquad\text{as } x\to z \text{ within } [0,1]^2,$$

where $|\cdot|$ is the Euclidean norm. Let $S$ be the diagonal matrix whose
$i$-th diagonal entry is $1$ if $z_i=0$ and $-1$ if $z_i=1$, so that $SDS$
is $D$ written in the coordinates $|x_i-z_i|$, which increase into the square.
Suppose that all four entries of $M=SDS$ are positive, and let $(a,b)$ and
$(c,d)$ be its rows. Put

$$\rho=\frac{a+d+\sqrt{(a-d)^2+4bc}}{2},$$

the spectral radius of $M$ and of $D$. With initial states in $[0,1]^2$ and the Euclidean distance, $z$ is [locally asymptotically stable](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-locally-asymptotically-stable-on.md) for $T$ relative to $[0,1]^2$ if $\rho<1$, and it is not [Lyapunov stable](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable-on.md) relative to $[0,1]^2$, that is unstable, if $\rho>1$. Nothing is asserted for $\rho=1$.

## Depends on

- [Local asymptotic stability of a point of a map, relative to a set](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-locally-asymptotically-stable-on.md)
- [Lyapunov stability of a point of a map, relative to a set](../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable-on.md)

## Proof depends on

None.

## Sources

- The stability notions are those of the linked definitions. The test is derived here.
