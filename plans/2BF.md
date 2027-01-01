# 2BF implementation notes · Political parties with free entry

Follow `[Gre94]` §7. The chapter calls the proof of Theorem 7.3 complex and refers to `[GrWe85]`. The proof here is our own and short. The papers were not compared.

1. **The model.** In [FreeEntry.lean](../GameTheoryLib/NormalForm/FreeEntry.lean), voters support a party only if they like it better than all others. A voter who likes two parties equally supports none of them, as in the source.
2. **A party at the border.** The proof looks at the positions on the left of a fixed party `r`. In Lean, `r` is in `WithTop A`, and `⊤` means that there is no such party. The induction is on `r`.
3. **The rightmost good party.** A party is good if it survives between `r` and some equilibrium on its own left. We take the rightmost good party. A new party on its right would give another good party there.
4. **Any large groups.** The proof only uses that a group is large enough if it contains a group that is large enough. So there is no count of voters in the proof, and the set of voters can be infinite.
5. **The example.** [EightVoters.lean](../GameTheoryLib/Examples/NormalForm/EightVoters.lean) is our own. A small computer search found the numbers, and Lean checks all pairs of parties.

**Compared with the source.**

- The source says that an entry equilibrium belongs to the coalition structure core of a game. Here `IsEntryEquilibrium.exists_le` says this directly for the voters, without this game.
- Theorem 7.5 says that seat equilibria can fail for each number of seats larger than one. Here there is only the example for two seats.

Not covered: Theorem 7.6 on the exact number of voters, and positions in a space of higher dimension.
