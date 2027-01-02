# Finite and infinite endpoint limits of Sobolev derivatives

Let $I=(a,b)$ be a nonempty open real interval, with either end allowed to be infinite, and let $m\ge1$ be an integer. Use complex $H^m(I)$: $f,f',\dots,f^{(m)}$ are in $L^2(I)$ and the derivatives of orders $0$ through $m-1$ have locally absolutely continuous representatives whose almost-everywhere derivatives are the next derivatives. For every $0\le j<m$, the locally absolutely continuous representative of $f^{(j)}$ has a finite one-sided limit at each endpoint. At an infinite endpoint the limit is zero. In particular the continuous representative of $f$ is bounded on $I$. No endpoint value is asserted for its highest $L^2$ derivative.

The same holds for every real interval $I$, open or not. At a finite boundary point of $I$ the limit is then taken within $I$, the point itself included if it belongs to $I$; so on $I=\{a\}$ it is the value at $a$. For empty $I$ there is nothing to prove.

## Proof sketch

Let $I$ have more than one point; the other cases are immediate. Write $v=f^{(j)}$ with $0\le j<m$, for its locally absolutely continuous representative.

- At a finite endpoint, the next derivative $v'$ is integrable on the finite tail by Cauchy–Schwarz against one. The fundamental theorem of calculus, applied to the real and imaginary parts, then gives the limit of $v$ through an absolutely convergent integral.
- At an infinite endpoint use $|v|^2$ instead. On each compact subinterval it is absolutely continuous, because the square norm is Lipschitz on bounded sets, with almost-everywhere derivative $2\operatorname{Re}(\overline v\,v')$. This derivative is integrable on the entire tail by Cauchy–Schwarz, so $|v|^2$ has a limit. A positive limit contradicts square integrability on an infinite tail, hence $v\to0$.

For $j=0$, the representative is continuous on $I$ and has a finite limit at each end, so it is bounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=107), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.7, (2.117)–(2.121) and Lemma 2.31 with its proof, p. 95.
