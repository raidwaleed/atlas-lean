# Number codes for local rules of moving-head machines

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A local rule consists of finite windows $R,W\subseteq\mathbb Z^d$, which may be empty, and a function

$$
f:\Sigma^R\times Q\longrightarrow\Sigma^W\times Q\times\mathbb Z^d.
$$

It gives a [moving-head machine](reversible-turing-machine-group.md) $T_f$. This page codes local rules, pairs of them and words in them by natural numbers. The numbers $d,n,k$ are fixed in advance and are not part of a code.

**Lists.** The code of a list $(a_1,\ldots,a_m)$ of natural numbers is the number with binary numeral

$$
1\;1^{a_1}0\;1^{a_2}0\;\cdots\;1^{a_m}0,
$$

where $1^a$ stands for $a$ digits $1$. The empty list has code $1$, and the list $(2,0)$ has numeral $11100$ and code $28$. To enter an integer $z$ in a list, use $2z$ if $z\ge 0$ and $-2z-1$ if $z<0$. To enter a vector of $\mathbb Z^d$, use its $d$ coordinates in order.

**Rules.** Order $\mathbb Z^d$ lexicographically. List the symbols of a pattern in the order of its sites, and order the patterns on a window lexicographically as such lists. The code of $f$ is the code of the list with these entries, in this order:

- $|R|$ and $|W|$;
- the vectors of $R$ and then those of $W$, each window in increasing order;
- for each input $(p,q)\in\Sigma^R\times Q$ with $f(p,q)=(w,r,v)$, the symbols of $w$, the state $r$ and the vector $v$. The inputs come in increasing order of $p$, and of $q$ for equal $p$.

**Pairs and words.** The code of a pair $(f,g)$ is the code of the list whose two entries are the codes of $f$ and $g$. A word is a finite sequence of letters. Each letter is a local rule $f$ or its formal inverse $f^{-1}$. The code of a word is the code of the list that has two entries for each letter: first $0$ for $f$ or $1$ for $f^{-1}$, then the code of $f$. The empty word has code $1$.

Distinct rules have distinct codes. The same holds for pairs and for words. No code is $0$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)

## Proof depends on

None.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://doi.org/10.1017/fms.2025.10118): Definition 2.1, p. 6, for local rules and their machines. The number codes are a convention of this page.
