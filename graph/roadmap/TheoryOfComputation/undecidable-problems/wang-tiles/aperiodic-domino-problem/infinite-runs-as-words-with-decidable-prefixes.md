# Infinite runs as words with decidable prefixes

A nondeterministic Turing machine $\mathcal M$ is given by a finite step table: finite sets of states and of tape letters with a blank, an initial state $q_{\mathrm{init}}$, and a finite set of steps $(q,a)\mapsto(q',b,m)$ with a move $m\in\{-1,0,1\}$, which may write the blank. Its tape is either two-sided, with the cells $\mathbb Z$, or one-sided, with the cells $1,2,\ldots$ and a rule for a left move at cell $1$ that either forbids the step or keeps the head at cell $1$. A run on the empty input starts on the blank tape with the head at cell $0$, or at cell $1$ for a one-sided tape, in the state $q_{\mathrm{init}}$. There is an algorithm that, given such a machine $\mathcal M$ and any state $q_0$, computes a finite
alphabet $\Gamma$, a subset $\Gamma_0\subseteq\Gamma$ and a decision procedure for a set $L$ of finite words over $\Gamma$ that contains
every prefix of each of its words, with the following property. Let $W$ be the set of the infinite words over $\Gamma$ all of whose finite
prefixes are in $L$. Then:

1. $W$ is nonempty if and only if $\mathcal M$ has an infinite run on the empty input;
2. some word in $W$ has infinitely many letters in $\Gamma_0$ if and only if $\mathcal M$ has an infinite run on the empty
   input that visits $q_0$ infinitely often.

## Depends on

- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
