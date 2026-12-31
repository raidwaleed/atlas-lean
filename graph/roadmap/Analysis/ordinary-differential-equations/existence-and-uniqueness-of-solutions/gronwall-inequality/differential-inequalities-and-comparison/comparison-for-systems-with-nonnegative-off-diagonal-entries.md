# Comparison for linear systems with nonnegative off-diagonal entries

Let $n\ge1$, let $J=[t_0,t_1]$ be a compact interval, and let $C\colon J\to\mathbb R^{n\times n}$ be continuous with $C_{ij}(t)\ge0$ for all $t\in J$ and $i\ne j$. Let $r\colon J\to\mathbb R^n$ be continuous, and let $x,y\colon J\to\mathbb R^n$ be continuously differentiable with

$$
\dot x(t)\le C(t)x(t)+r(t),\qquad \dot y(t)\ge C(t)y(t)+r(t)\qquad(t\in J)
$$

and $x(t_0)\le y(t_0)$, with all inequalities entrywise. Then $x(t)\le y(t)$ for all $t\in J$.

For $x=0$ and $r=0$ this says that a function with $\dot y\ge C(t)y$ that starts with nonnegative entries keeps nonnegative entries.

## Depends on

None.

## Proof depends on

- The library theorem `CooperativeComparison.nonneg_of_mulVec_le_deriv`, in `MathlibExt.Analysis.ODE.CooperativeComparison`: a function $u$ that is continuous on $[0,b]$, satisfies $\dot u\ge Au$ on $(0,b]$ and starts with nonnegative entries keeps nonnegative entries, if the off-diagonal entries of $A$ are nonnegative and its row sums are bounded above

This page is the form of that theorem for two functions and any initial time.

## Expansion

No further steps need pages.

## Sources

- The statement in this form is derived here from the library theorem named above.
