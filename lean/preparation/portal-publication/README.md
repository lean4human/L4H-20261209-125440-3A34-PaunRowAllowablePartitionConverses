# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Păun’s row-allowable partition converses for Theorems 1.20 and 1.21

## Original statement

    Let $t\ge 2$, let $d_0,\ldots,d_t$ be positive integers, and let $P_s$ be a nonnegative real $d_{s-1}\times d_s$ matrix for $1\le s\le t$. Suppose that each factor is row-allowable, meaning that every row has a positive entry.
    
    For row and column partitions $\Delta$ and $\Sigma$, say that $P$ is $[\Delta]$-positive on $\Sigma$ if for every $V\in\Sigma$ there is a block $U\in\Delta$ such that $\sum_{j\in V}P_{ij}>0$ for every $i\in U$.
    
    Given endpoint partitions $\Delta_0$ and $\Delta_t$, ask for intermediate partitions $\Delta_1,\ldots,\Delta_{t-1}$ such that each $P_s$ is $[\Delta_{s-1}]$-positive on $\Delta_s$. Are both of the following converses valid for all such chains?
    
    1. **Theorem 1.20.** For arbitrary prescribed endpoint partitions, do the intermediate partitions necessarily exist if $P_1\cdots P_t$ is $[\Delta_0]$-positive on $\Delta_t$?
    2. **Theorem 1.21.** Prescribe the single block of all $d_0$ row indices at the first endpoint and the partition into singleton column indices at the last endpoint. Do the intermediate partitions necessarily exist if every entry of $P_1\cdots P_t$ is strictly positive?

## Source or original work

    Udrea Păun, G⁺ Method and Černý Conjecture, arXiv:2611.41266v1 (30 November 2026), §1, Remark 1.22, printed and PDF p. 13.

## Definitions and assumptions

    All index sets are finite and nonempty, and the factors may be rectangular. Each partition consists of nonempty pairwise disjoint blocks covering the entire index set. The witnessing input block $U$ can depend on the output block $V$. Both converses keep the prescribed endpoints fixed.
