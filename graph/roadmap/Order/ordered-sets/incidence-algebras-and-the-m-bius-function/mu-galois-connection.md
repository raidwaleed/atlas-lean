# Rota's Galois connection theorem for Möbius functions

Let $P$ and $Q$ be locally finite posets with decidable equality. Write $\mu_P$ and $\mu_Q$
for their Möbius functions with values in a ring $R$. Suppose $f : P \to Q$ and $g : Q \to P$
form a Galois connection: for all $x \in P$ and $y \in Q$,

$$f(x) \le y \quad\Longleftrightarrow\quad x \le g(y).$$

Then for every $a \in P$ and $b \in Q$,

$$\sum_{a \le x,\ f(x) = b} \mu_P(a,x) = \sum_{y \le b,\ g(y) = a} \mu_Q(y,b).$$

The Galois connection gives $x \le g(b)$ when $f(x) = b$, and $f(a) \le y$ when $g(y) = a$.
The sums therefore range over parts of the finite intervals $[a,g(b)]$ and
$[f(a),b]$, respectively. An empty sum is zero. Neither poset needs a least or greatest element.

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge Studies in Advanced Mathematics 49, Cambridge University Press, 2012, Chapter 3.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 2 (1964), 340–368.
