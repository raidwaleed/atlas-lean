# Carmichael's function

For a positive integer $n$, Carmichael’s function $\lambda(n)$ is the least positive integer $e$ for which $u^e=1$ for every invertible residue class $u$ modulo $n$. For the trivial unit group at $n=1$ the least such exponent is one. At zero the arithmetic function is defined to have value $\lambda(0)=0$.

## Idea

Modulo eight the units are $1,3,5,7$. Every one of them squares to $1$, but not every one equals $1$. The least common exponent is therefore two, even though there are four units.

## Statements

- [The least common exponent of the units modulo a positive integer](the-least-common-exponent-of-the-units-modulo-a.md) — `ArithmeticFunction.carmichael`.

## In Mathlib

- [`ArithmeticFunction.carmichael_dvd_totient`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/ArithmeticFunction/Carmichael.lean#L78 "ArithmeticFunction.carmichael_dvd_totient") — the universal exponent divides Euler’s totient.
