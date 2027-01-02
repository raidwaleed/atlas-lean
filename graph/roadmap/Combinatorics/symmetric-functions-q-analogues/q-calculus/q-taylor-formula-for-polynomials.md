# $q$-Taylor formula for polynomials over a field

Let $K$ be a field and let $q \in K$. For an integer $n \ge 0$ put $[n]_q = 1 + q + \cdots + q^{n-1}$, so that $[0]_q = 0$, and $[n]_q! = [1]_q [2]_q \cdots [n]_q$, so that $[0]_q! = 1$. The $q$-derivative is the $K$-linear map $D_q : K[x] \to K[x]$ with $D_q(1) = 0$ and $D_q(x^n) = [n]_q x^{n-1}$ for $n \ge 1$; hence $(q-1)\,x\,(D_q f)(x) = f(qx) - f(x)$ for every $f \in K[x]$.

Let $N \ge 0$ be an integer such that $[n]_q \ne 0$ in $K$ for $1 \le n \le N$. Then for every $a \in K$ and every polynomial $f \in K[x]$ of degree at most $N$,

$$f(x) = \sum_{n=0}^{N} \frac{(D_q^n f)(a)}{[n]_q!} \prod_{i=0}^{n-1} (x - q^i a),$$

where $D_q^n$ is the $n$-th iterate of $D_q$ and the empty product, for $n = 0$, is $1$.

## Expansion

Put $P_n(x) = \prod_{i=0}^{n-1} (x - q^i a)$. The rule $D_q(fg)(x) = (D_q f)(x)\, g(qx) + f(x)\, (D_q g)(x)$, applied to $P_{n+1}(x) = P_n(x)\,(x - q^n a)$, gives $D_q P_n = [n]_q P_{n-1}$ for $n \ge 1$ by induction. Moreover $P_n(a) = 0$ for $n \ge 1$, and $P_0 = 1$. The polynomials $P_0, \dots, P_N$ are monic of degrees $0, \dots, N$, so they form a basis of the space of polynomials of degree at most $N$; applying $D_q^m$ to the expansion of $f$ in this basis and evaluating at $a$ gives $[m]_q!$ times the $m$-th coefficient. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kac and Cheung's book for the $q$-Taylor formula for polynomials, compare the statement with it, the hypothesis on $[n]_q$ included, and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Kac and P. Cheung, *Quantum Calculus*, Universitext, Springer, 2002 (not read; unverified).
