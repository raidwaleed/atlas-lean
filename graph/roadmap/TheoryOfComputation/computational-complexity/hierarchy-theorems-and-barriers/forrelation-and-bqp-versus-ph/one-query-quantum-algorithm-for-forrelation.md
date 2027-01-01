# A one-query quantum algorithm estimating forrelation

For a natural number $n$ (including $n=0$), put $N=2^n$, identify inputs $x\in\{0,1\}^n$ with their sets of one coordinates, and read the outputs of Boolean functions $f,g$ on $\{0,1\}^n$ as $+1$ for true and $-1$ for false. Their forrelation is

$$\Phi(f,g)=\frac{1}{N^{3/2}}\sum_{x,y\in\{0,1\}^n}f(x)\,(-1)^{x\cdot y}\,g(y).$$

There is a constant $C$ such that for every $n$ there are two quantum query algorithms, independent of the oracles, on a register of $n$ input qubits, a selector qubit and an answer qubit, each starting with all qubits $0$ and accepting when the measured selector is $0$:

- the first makes a single query to the combined bit oracle, which returns $f(x)$ on $(x,\text{selector}=0)$ and $g(x)$ on $(x,\text{selector}=1)$;
- the second makes one bit-oracle query to $f$ followed by one to $g$.

A bit-oracle query XORs the complement of the Boolean output into the answer qubit, and true encodes $+1$. Each algorithm uses at most $C(n+1)$ additional gates, each an exact complex unitary acting on at most two qubits (tensored with the identity on the others, with unrestricted connectivity), and for every pair $f,g$ each algorithm accepts with probability exactly

$$\frac{1+\Phi(f,g)}{2}.$$

## Proof sketch

For the two-query algorithm, prepare $N^{-1/2}\sum_x |x\rangle$ and a selector in $|+\rangle$. On one selector branch apply the phase oracle for $f$, apply $H^{\otimes n}$, apply the phase oracle for $g$, and interfere this branch with the unchanged uniform branch by a Hadamard on the selector. Each controlled phase query uses the bit oracle with the answer qubit in $|-\rangle$ on the active branch and $|+\rangle$ on the other, undoing this preparation afterwards. The overlap equals $N^{-3/2}\sum_{x,y} f(x)(-1)^{x\cdot y}g(y) = \Phi(f,g)$, so the test accepts with probability $(1 + \Phi)/2$.

## Sources

- Scott Aaronson, Andris Ambainis, "Forrelation: a problem that optimally separates quantum from classical computing", SIAM Journal on Computing 47(3) (2018), STOC (2015); arXiv:1411.5729.
