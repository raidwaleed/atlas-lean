# Extremal size bounds in Erdős Problem 888

Let $F(n)$ be the largest size of a set $A\subseteq\{1,\ldots,n\}$ with the following property: for all $a,b,c,d\in A$ with $a\le b\le c\le d$, if $abcd$ is a square then $ad=bc$. Repetitions are allowed. Write $g(n)=n\log\log n/\log n$ for $n\ge 3$.

**Proof target.** Establish all four assertions as $n\to\infty$:

1. $F(n)=\Theta(g(n))$.
2. $F(n)=o(n)$.
3. $n/\log n=O(F(n))$.
4. There is a real sequence $c_n\to 0$ such that $F(n)\ge (1+c_n)g(n)$ for all sufficiently large $n$.

The fourth assertion specifies the leading coefficient $1$ in a lower bound, not an asymptotic equality.

## Remarks

Erdős Problem 888 asks for the size of the largest $A\subseteq\{1,\ldots,n\}$ such that $ad=bc$ whenever $a\leq b\leq c\leq d$ are elements of $A$ with $abcd$ a square. It is posed in Erdős Problems, Problem 888 (erdosproblems.com/888), which reports (as of 28 November 2026) that the lower bound $(1+o(1))\frac{\log\log n}{\log n}n$ is “up to constants … best possible” and that “this was proved by GPT-5.5 Pro (prompted by Chojecki)”, with a proof summary in its comments (unrefereed).

Source: Erdős Problems #888, https://www.erdosproblems.com/888; A
square-product rigidity problem of Erdős, Sárközy and Sós (draft, 24 April 2026),
https://www.ulam.ai/research/erdos888.pdf.
