# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vasilyev’s Question 7.12 on the minimum modification density tending to zero

## Original statement

    Does the minimum modification density $\delta_k$ tend to zero as $k\to\infty$?

## Source or original work

    Oleg Vasilyev, Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph, arXiv:2611.20344v2 (18 November 2026). §7, first sentence of Question 7.12, printed and PDF p. 33. “Does $\delta_k\to 0$ (Table 6.2)?” Definition 1.1 on p. 2 gives the steps, Definition 5.3 on p. 21 gives the residue graph, and Definition 5.10 on p. 24 gives uniform descent. The paragraph beginning “For every k” and Table 6.2 on p. 30 define the minimum and give finite bounds.

## Definitions and assumptions

    Let $P=\{1,2,3,\ldots\}$. For each integer $k\ge1$, put $M=2^k$. Each subset $A\subseteq\mathbb{Z}/M\mathbb{Z}$ specifies the up steps on the periodic set $S_A=\{x\in P\mid x\bmod M\in A\}$. For $x\in P$, use the steps
    $$
    U(x)=\left\lceil\frac{3x}{2}\right\rceil,\qquad
    D(x)=\left\lceil\frac{x}{2}\right\rceil,\qquad
    T_{S_A}(x)=
    \begin{cases}
    U(x) & x\in S_A,\\
    D(x) & x\notin S_A.
    \end{cases}
    $$
    For each residue $r$, choose its representative $\widehat r\in[1,M]$. The residue graph $R_k(S_A)$ has vertex set $\mathbb{Z}/M\mathbb{Z}$ and two edges at each $r$ as follows.
    $$
    g_A(r)=T_{S_A}(\widehat r)\bmod M,\qquad
    r\longrightarrow g_A(r),\quad
    r\longrightarrow (g_A(r)+M/2)\bmod M.
    $$
    Let $\mathcal{U}_k$ be the family of all $A$ for which $S_A$ is uniformly descending. This means that every simple directed cycle $r_0\to r_1\to\cdots\to r_\ell=r_0$ of positive length $\ell$ satisfies
    $$
    a=\#\{i\mid 0\le i<\ell,\ r_i\in A\},\qquad 3^a<2^\ell.
    $$
    Let $O=\{1,3,5,\ldots\}$ and let $O_M$ be the odd residues modulo $M$. Write $\triangle$ for symmetric difference. Both removing an odd residue and adding an even residue count as one change. Since each residue class contributes density $1/M$, the natural density and its minimum are
    $$
    \operatorname{dens}(S_A\triangle O)
     =\lim_{N\to\infty}\frac{\#((S_A\triangle O)\cap[1,N])}{N}
     =\frac{\#(A\triangle O_M)}{2^k},\qquad
    \delta_k=\min_{A\in\mathcal{U}_k}\frac{\#(A\triangle O_M)}{2^k}.
    $$
    The family $\mathcal{U}_k$ contains the empty set, whose cycles have only down steps, so the minimum is attained.
