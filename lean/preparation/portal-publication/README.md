# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s conjecture on complete homogeneous triple products for log-convex sequences

## Original statement

    Let $(x_k)_{k\ge1}$ be any log-convex sequence of positive real numbers, and let $n,p,j$ be integers with $1\le j\le p\le n$. For the prefix $X_m=(x_1,\ldots,x_m)$, define the complete homogeneous symmetric polynomial by
    
    $$
    h_d(X_m)=\sum_{1\le i_1\le\cdots\le i_d\le m} x_{i_1}\cdots x_{i_d},
    \qquad h_0(X_m)=1.
    $$
    
    Gy conjectures that
    
    $$
    \frac{h_{n-p}(X_{p+1})\,h_{p-j}(X_{j+1})}
         {h_{n-p}(X_p)\,h_{p-j}(X_j)}
    \;\ge\;
    \frac{h_{n-j}(X_{j+1})}{h_{n-j}(X_j)}.
    $$

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), Article A108. DOI 10.5281/zenodo.22082106. Section 3, printed page 6, the second displayed inequality in Conjecture 3.1 and the sentence reversing the inequalities for log-convex sequences.

## Definitions and assumptions

    Log-convexity means $x_{k+1}^2\le x_kx_{k+2}$ for every integer $k\ge1$. Positivity means $x_k>0$ for every integer $k\ge1$, and ensures that all denominators in the displayed inequality are positive.
