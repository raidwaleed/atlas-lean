# Coroutines with recursive procedures simulate two-stack machines

There is a computable map that sends a [two-stack machine](two-stack-machines.md) $M$ and an input word $w$ of it to a program $S$ of [Clarke's coroutine language](clarke-s-coroutine-language.md) $L_{c,r}$ with the following properties.

1. $S$ is a list of assignments followed by one coroutine, each of whose two routines declares one procedure without parameters that calls itself. All assignments of $S$ have the form $x:=y$ for variables $x,y$, and all tests of $S$ are Boolean combinations of equations between variables.
2. $S$ has two variables $z_0,z_1$ that it never assigns. For every interpretation $I$ whose domain has at least two elements and every initial state in which $z_0$ and $z_1$ have different values, $S$ terminates in $I$ if and only if $M$ halts on $w$.

The first routine works on the stack $L$ and the second on the stack $R$. The nested active calls of its procedure hold the letters of the stack in their local variables, one letter in each call and from the bottom to the top, inside a first call that marks the bottom.

## Depends on

- [Two-stack machines](two-stack-machines.md)
- [Clarke's coroutine language](clarke-s-coroutine-language.md)
- [Algol-like programs with procedure parameters](algol-like-programs-with-procedure-parameters.md), for assignments, tests, loops, blocks and local variables

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- E. M. Clarke Jr., [Programming Language Constructs for Which It Is Impossible To Obtain Good Hoare Axiom Systems](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf), *Journal of the ACM* 26(1):129–147, 1979, compare §8, proof of Lemma 8.1, pp. 144–145, including Figure 3. The statement for this machine model and the proof are derived here.
