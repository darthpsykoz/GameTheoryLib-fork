# 2AA implementation notes · Many sellers who only choose a place

Follow `[GT92]`, §4.1 (pages 299–300). This continues [2Z](2Z.md) (two sellers with prices). All letters for phase 2 are used, so the next one is `AA`.

1. In [PlacesOnLine.lean](../GameTheoryLib/NormalForm/PlacesOnLine.lean), the share of a seller is the length of the set of customers without a nearer
   seller, divided by the number of sellers at this place. This is the definition of the source for every number of sellers.
2. Divide this set into a left and a right market. All proofs use the next seller on the left and on the right.
3. The source refers to papers of Eaton and Lipsey (1975) and of Denzau and others (1985) for the proofs. We did not read them. The proofs here are our own.
4. The main theorem is an exact condition: no share is smaller than any left or right market, and the first and the last seller are not alone.
5. In [PlacesOnLineCount.lean](../GameTheoryLib/NormalForm/PlacesOnLineCount.lean), the middle points of equal parts give an equilibrium for two
   sellers and for all numbers from four on. For two, four and five sellers, this is the only equilibrium, up to the order of the sellers.
6. The numbers in [SixStations.lean](../GameTheoryLib/Examples/NormalForm/SixStations.lean) are our own.

**A finding about the source** (see the [errata](HGT-errata.md#six-and-more-sellers))**.** For at least six sellers, the source says that the equilibria are characterized by four conditions: (i) at most two
sellers have the same place, (ii) the sellers at the borders are in pairs, (iii) sellers in pairs have equal sales, and (iv) sellers who are alone
have at least these sales, and at most two times these sales. The conditions are necessary (`IsBalanced.card_le_two`,
`IsBalanced.share_le_two_mul`), but not enough. The places `1/4, 1/4, 1/3, 2/3, 3/4, 3/4` satisfy all four conditions with the sales `7/48` and
`5/24`. But a seller who goes a little to the left of `1/4` gets nearly `1/4` (`SixStations.conditions_not_enough`). What is missing is that no left
or right market is larger than the sales of a seller in a pair.

Not covered: infinitely many equilibria for more than six sellers, other distributions of the customers (for two sellers, see [2S](2S.md)), equilibria with random places, and sellers who come one after
the other (§4.2).

For mixed strategies, see [2BB](2BB.md).
