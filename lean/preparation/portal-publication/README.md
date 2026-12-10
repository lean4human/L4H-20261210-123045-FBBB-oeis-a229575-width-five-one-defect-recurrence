# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The width-five recurrence for one-defect four-colourings (OEIS A229575)

## Original statement

    Let $a(n)$ count colourings of an $n\times 5$ grid with colours from $\{0,1,2,3\}$, exactly one defect and the row-major colour convention below. Does the empirical recurrence in OEIS A229575 hold for every natural number $n>7$?
    
    $$
    a(n)=6a(n-1)-13a(n-2)+12a(n-3)-4a(n-4).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229575 (entry dated 26 September 2013), NAME, OFFSET and FORMULA, first empirical line. The archived recurrence line is unsigned and undated.

## Definitions and assumptions

    The grid has $n$ rows and five columns. Bonds join horizontally, vertically, diagonally or antidiagonally adjacent cells. Each bond is counted once and the boundaries are free. A defect is a bond whose two cells have the same colour.
    
    Read cells row by row, from left to right within each row. The distinct colours that occur must first appear in the order $0,1,2,3$, stopping once all used colours have appeared. This selects one colouring per relabelling of the colours. Cell positions remain distinct. The recurrence is an equality in $\mathbb{Z}$.
