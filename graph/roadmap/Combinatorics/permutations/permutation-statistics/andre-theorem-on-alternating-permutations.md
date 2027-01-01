# André's theorem on alternating permutations

For an integer $n \ge 0$ let $E_n$ be the number of permutations $a_1 a_2 \cdots a_n$ of $\{1, 2, \dots, n\}$, in one-line notation, with $a_1 > a_2 < a_3 > a_4 < \cdots$: for $1 \le i \le n-1$, $a_i > a_{i+1}$ if $i$ is odd and $a_i < a_{i+1}$ if $i$ is even. Thus $E_0 = E_1 = 1$. Then, as formal power series in $x$ with rational coefficients,

$$\sum_{n \ge 0} E_n \frac{x^n}{n!} = \sec x + \tan x,$$

where $\sec x = 1/\cos x$ and $\tan x = \sin x/\cos x$.

## Expansion

- Source-check: look in Stanley's survey for André's theorem, compare the statement with it, the convention $a_1 > a_2$ included, and give the place.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

The recurrence and the differential equation below are those of the Wikipedia source, section *André's theorem*; the last step, which determines the coefficients from the equation instead of solving it, is given here and is not the source's.

The map $a_i \mapsto n + 1 - a_i$ shows that $E_n$ also counts the permutations with $a_1 < a_2 > a_3 < \cdots$. For $n \ge 1$, take a permutation of $\{1, \dots, n+1\}$ of one of the two kinds and cut it at its greatest letter. The $k$ letters before it, read backwards, and the $n-k$ letters after it are words that alternate and begin with an ascent if they have at least two letters, and any two such words can be glued in this way. Hence $2E_{n+1} = \sum_{k=0}^{n} \binom{n}{k} E_k E_{n-k}$ for $n \ge 1$. With $E_0 = E_1 = 1$, this says that the series $y$ on the left satisfies $2y' = y^2 + 1$ and has constant term $1$. The series $\sec x + \tan x$ satisfies the same equation with the same constant term, and these two conditions determine the coefficients one after the other.

## Sources

- R. P. Stanley, "A survey of alternating permutations", in *Combinatorics and Graphs*, Contemporary Mathematics 531, American Mathematical Society, 2010, 165–196 (not read; unverified).
- Wikipedia, *Alternating permutation*, <https://en.wikipedia.org/wiki/Alternating_permutation>, retrieved 1 January 2027, sections *Definitions* (the two conventions, the complement map between them, and the permutations of lengths $0$ and $1$) and *André's theorem* (the recurrence and the exponential generating function $\sec x + \tan x$ of the numbers of alternating permutations).
