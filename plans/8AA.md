# 8AA implementation notes · Votes in a space

Follow `[Str94]`, §6 (pages 1144–1148), with the votes of [8Z](8.md#8z-votes-over-several-options).

1. In [SpatialVoting.lean](../GameTheoryLib/Coalitional/SpatialVoting.lean), voter `i` values an option at minus its distance to the ideal point `v i`. So
   the relation `Defeats` of 8Z can be used again. The source calls the stable options the core. We use another name, because the core of a coalitional game
   is a different set.
2. The source only looks at majorities of an odd number of voters, and for simplicity mostly at the plane. It states Theorem 6.2 for all dimensions and
   gives the idea of the proof for the plane. Here all voting rules and all dimensions are allowed. A median line in the source is then a hyperplane such
   that no open side of it wins.
3. The test with convex hulls (`isStableOption_iff`) and the theorem on the Nakamura number (`forall_exists_isStableOption_iff`) are not in this section of
   the source. The proofs are our own. The first direction uses Helly's theorem from Mathlib. For the other direction, put the voters on the corners of a
   simplex.
4. For the uniqueness (Theorem 6.1a), it is enough that a coalition or its complement always wins. This is true for a majority of an odd number of voters.
5. In [VotingChaos.lean](../GameTheoryLib/Coalitional/VotingChaos.lean), prove McKelvey's theorem (Theorem 6.2). The source gives a proof idea for the plane:
   reflect a point in the three sides of a triangle of median lines, again and again. Our proof is different. It uses the smallest ball that contains all
   options that can be reached. So it needs no median lines, and it is true for all voting rules in which all voters together can win.
6. The source defines the top cycle with chains that start at the better option. `Relation.TransGen (G.Defeats u) y x` has the same direction: `y` defeats an
   option, and so on, until some option defeats `x`.

Not covered: Plott's condition with lines through one voter (Theorem 6.1b, which needs different ideal points), the claim that an empty core is the generic case (Theorem 6.1c), and the strong
point (Theorem 6.3).
