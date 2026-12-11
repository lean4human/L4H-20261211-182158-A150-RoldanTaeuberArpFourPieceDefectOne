# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can four pieces have defect one in the Sophie Taeuber-Arp problem?

## Original statement

    Is it true that for every integer $n\ge 1$, the regular triangular-lattice hexagon $\operatorname{hex}(n)$ of side length $n$ has no partition into exactly four pairwise noncongruent convex polyiamonds whose defect is exactly $1$?
    
    Prove this universal exclusion or give a counterexample consisting of a side length and a partition. For piece areas $A_1,\ldots,A_4$, a counterexample must satisfy
    $$
    \max_{1\le i\le 4} A_i-\min_{1\le i\le 4} A_i=1.
    $$

## Source or original work

    Érika Roldán poses the defect-one subquestion in The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds, in item Two of the further open problems in Section Ten, page thirty-six.

## Definitions and assumptions

    The sides of $\operatorname{hex}(n)$ lie on lines of the unit triangular lattice. A convex polyiamond is a nonempty union of whole unit lattice triangles that is a convex polygon. Its area is the number of unit triangles it contains. The four pieces have pairwise disjoint interiors and their union is the whole hexagon. Two pieces are congruent if a Euclidean isometry of the plane takes one onto the other. Reflections are allowed in this congruence test. The defect is the largest piece area minus the smallest piece area.
