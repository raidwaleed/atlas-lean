# BIMATRIX: Nash equilibria of a two-player game

Fix a polynomial $p$ with natural-number coefficients. BIMATRIX with answers of length bounded by $p$ is the following [search relation](../../../TheoryOfComputation/complexity-classes/total-search-problems/search-rel.md) on bitstrings.

A rational number is coded by natural numbers $((a,b),q)$ with $q>0$, which stand for $(a-b)/q$; the code need not be in lowest terms. An instance is a tuple $(m,n,A,B)$ of numbers $m,n\ge1$ of pure strategies of players 1 and 2 and two $m\times n$ matrices $A$, $B$ of rational codes, the payoffs of players 1 and 2. An answer is a pair of lists of $m$ and $n$ rational codes, the probabilities of a mixed strategy $x$ of player 1 and of a mixed strategy $y$ of player 2. Instances and answers are written as bitstrings with natural numbers in binary.

- If a bitstring $s$ codes an instance $(m,n,A,B)$, its answers are the codes, of length at most $p(|s|)$, of the pairs $(x,y)$ that are Nash equilibria of the game: $x'^{\mathsf T}Ay\le x^{\mathsf T}Ay$ and $x^{\mathsf T}By'\le x^{\mathsf T}By$ for all mixed strategies $x'$ and $y'$.
- Every other bitstring has exactly one answer, the empty bitstring.

## Sources

- X. Chen, X. Deng and S.-H. Teng, "Settling the Complexity of Computing Two-Player Nash Equilibria", arXiv:0704.1678, §2, pp. 10–12, and §3.1, p. 14 (not read; unverified).
- T. Roughgarden, CS364A Lecture #20: Mixed Nash Equilibria and PPAD-Completeness, Stanford University (2013), Sections 1–2 (the bimatrix problem and search problems) (not read; unverified).
