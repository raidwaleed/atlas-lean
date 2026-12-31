# A four-counter machine for successively longer bounded runs

Let $M$ be a deterministic [two-register Minsky program](two-register-minsky-programs-and-reachability.md)
with start line $s$. Use a finite table with explicit successor lines, treating a missing
instruction at the start or a target as a halt. A halt has no successor. Write $I(Z,p)$
for incrementing counter $Z$ and going to $p$, and $D(Z,p,r)$ for going to $p$ without
change if $Z=0$, otherwise subtracting one from $Z$ and going to $r$. Each counts as one
step. All counters take values in $\mathbb N$.

There is a computable transformation of finite program tables taking $M$ to the following
deterministic program $S(M)$ with exactly four counters $X,Y,B,C$. The reset line is $R$.
The six lines of the reset routine are

$$
\begin{aligned}
R   &: D(X,L_Y,L_X), & L_X &: D(X,L_Y,L_X), & L_Y &: D(Y,T,L_Y),\\
T   &: D(C,A,U),     & U   &: I(B,T),       & A   &: I(B,H_s).
\end{aligned}
$$

For each line $q$ of $M$ there is a line $H_q$. If $q$ halts, $H_q$ halts without testing
$B$. Otherwise the program has the three lines

- $H_q$: execute $D(B,R,K_q)$.
- $K_q$: execute $I(C,P_q)$.
- $P_q$: execute the instruction at $q$ on $X,Y$ (the first and second source counters,
  respectively), replacing every successor $p$ by $H_p$.

All the indicated labels are distinct and there are no other lines. The simulated line
is part of the finite control, not the contents of a counter.

From $R$ with arbitrary $X,Y$ and $B=b$, $C=c$, the program reaches $H_s$ with
$(X,Y,B,C)=(0,0,n,0)$ for $n=b+c+1$. It simulates the run of $M$ from $(s,0,0)$ for
at most $n$ steps. For every $0\le i\le n$ for which the source run has a configuration
$(q,x,y)$ after $i$ steps, the corresponding simulator configuration after $i$ simulated
steps is at $H_q$ with $(X,Y,B,C)=(x,y,n-i,i)$.

If $M$ reaches a halt after $h\le n$ steps, including $h=0$ and $h=n$, the simulator
halts there. Otherwise it returns to $R$ after $n$ simulated steps with $(B,C)=(0,n)$.
The next round then has budget $n+1$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md), for the atomic instructions with explicit successors

## Proof depends on

None.

## Expansion

Specify the translation on finite tables and the simulation invariant at each $H_q$.
Distinguish reaching a halt on the last allowed step from reaching a nonhalting line
with no remaining budget.

## Sources

- The construction and its bounded simulation property are derived here.
