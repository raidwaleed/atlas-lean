# Conjecture holds

Let $f_k(n)$ be the maximum chromatic number of a graph on $n$ vertices that contains no $K_k$
([F](f.md)). The statement recorded here is the conjunction of the following five estimates, all as $n \to \infty$; the first is the question posed in Erdős Problems, Problem 920 (erdosproblems.com/920). Here $A \ll B$ and $B \gg A$ mean $A = O(B)$, and
$A \asymp B$ means $A \ll B$ and $B \ll A$:

1. for every $k \geq 4$ there is a constant $c_k > 0$ with
   $f_k(n) \gg n^{1-1/(k-1)}/(\log n)^{c_k}$;
2. for every $k \geq 3$, $f_k(n) \ll \bigl(n \log\log n/\log n\bigr)^{1-1/(k-1)}$;
3. $f_3(n) \asymp (n/\log n)^{1/2}$;
4. $f_4(n) \gg n^{2/3}/(\log n)^{4/3}$;
5. for every $k \geq 5$ there is a constant $c_k > 0$ with
   $f_k(n) \gg n^{1-1/(k-1)}/(\log n)^{c_k}$.

The conjecture is that all five hold.

## Reports of progress

Erdős Problems, Problem 920, reports (as of 28 November 2026) that the lower bound $R(4,m) \gg m^3/(\log m)^4$ of Mattheus and Verstraete (Ann. of Math. 199 (2024), 919–941) “implies” $f_4(n) \gg n^{2/3}/(\log n)^{4/3}$ and that “a positive answer to this question for all $k\geq 5$ follows from the lower bound in [986] given by Bradač” (D. Bradač, arXiv:2605.28793; unrefereed).

Source: Erdős Problems #920, https://www.erdosproblems.com/920;
Erdős Problems #986, https://www.erdosproblems.com/986; Erdős Problems #1104,
https://www.erdosproblems.com/1104; D. Bradač, Off-diagonal Ramsey numbers, arXiv:2605.28793v3,
https://arxiv.org/abs/2605.28793v3; S. Mattheus, J. Verstraete, The asymptotics of r(4,t),
arXiv:2306.04007, https://arxiv.org/abs/2306.04007.
