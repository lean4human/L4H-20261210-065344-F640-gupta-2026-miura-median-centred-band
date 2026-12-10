# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gupta’s median-centred band inequality on rectangular grids

## Original statement

    For every such grid and function $\varphi$, is it true that for any integer median $k_\varphi$ of $\varphi$, any integer median $k_a$ of $a$, and every integer $t\ge 1$,
    
    $$B_{\varphi,k_\varphi}(t)\ge B_{a,k_a}(t)?$$

## Source or original work

    Chakshu Gupta, “Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and diameter”, arXiv:2606.22614v2 (24 June 2026). §4, printed and PDF p. 16, fixed text lines 827–834. The paragraph immediately after Conjecture 4.6 begins “Exhaustive enumeration confirms the conjecture” and states $B_\varphi(t)\ge B_a(t)$. The grid is defined in §2, p. 2. The grid-function domain and orientation are set out in §4, pp. 14–15, and $a(i,j)=i+j$ is given at the top of p. 16.

## Definitions and assumptions

    Let $m$ and $n$ be integers with $m\ge n\ge 1$. The grid $G_{m,n}$ has cells $(i,j)$ with $1\le i\le m$ and $1\le j\le n$, with edges between horizontal or vertical neighbours. Let $\varphi:G_{m,n}\to\mathbb{Z}$ satisfy $|\varphi(u)-\varphi(v)|\le 1$ along every edge, and set $a(i,j)=i+j$.
    
    An integer median of a function $f$ on the grid is an integer $k$ such that at most half the cells have $f(v)<k$ and at most half have $f(v)>k$. For a positive integer $t$, put
    
    $$B_{f,k}(t)=\#\{v\in G_{m,n}:|f(v)-k|\le t-1\}.$$
