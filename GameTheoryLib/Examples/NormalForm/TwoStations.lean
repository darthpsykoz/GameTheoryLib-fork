module

public import GameTheoryLib.NormalForm.HotellingLine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two providers with one station each

Users are spread evenly along a street of length one. Two providers have one base station each. A
user pays the price of the provider and also has a cost for the distance to the station, for example
the transmit power.

- If the cost is the square of the distance, then the providers place their stations at the two ends
  of the street. Each one asks the price `1` and gets half of the users.
- Stations at `1 / 3` and `2 / 3` are nearer to the users. But then the prices are only `1 / 3`.
- If the cost is the distance itself, then stations at `1 / 4` and `3 / 4` have an equilibrium with
  the prices `1`. Stations at `1 / 3` and `2 / 3` have no equilibrium: at the prices `1`, a provider
  gains by the price `3 / 5`, because then all users change to this provider.

The numbers are our own.

Reference: Gabszewicz and Thisse, *Location*, in *Handbook of Game Theory* 1 (1992), §2.
-/

namespace GameTheoryLib.Examples.TwoStations

public section

/-- With square costs, stations at both ends of the street have the prices `1`. -/
theorem prices_at_ends (p q : ℝ) :
    IsPriceEquilibrium (marketShare (fun d => 1 * d ^ 2) 0 1) p q ↔ p = 1 ∧ q = 1 := by
  rw [isPriceEquilibrium_quadratic_iff one_pos le_rfl one_pos le_rfl]
  norm_num

/-- With square costs, each provider earns `1 / 2` at the ends of the street. -/
theorem profit_at_ends : placeProfit 1 0 1 = 1 / 2 := by
  rw [placeProfit, ite_eq_left zero_le_one]
  norm_num

/-- With square costs, stations at `1 / 3` and `2 / 3` have the prices `1 / 3`. -/
theorem prices_at_thirds (p q : ℝ) :
    IsPriceEquilibrium (marketShare (fun d => 1 * d ^ 2) (1 / 3) (2 / 3)) p q ↔
      p = 1 / 3 ∧ q = 1 / 3 := by
  rw [isPriceEquilibrium_quadratic_iff one_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- With linear costs, stations at `1 / 4` and `3 / 4` have the prices `1`. -/
theorem linear_prices_at_quarters (p q : ℝ) :
    IsPriceEquilibrium (marketShare (fun d => 1 * d) (1 / 4) (3 / 4)) p q ↔ p = 1 ∧ q = 1 := by
  rw [isPriceEquilibrium_linear_iff one_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- With linear costs, stations at `1 / 3` and `2 / 3` have no equilibrium of the prices. -/
theorem no_linear_prices_at_thirds :
    ¬ ∃ p q, IsPriceEquilibrium (marketShare (fun d => 1 * d) (1 / 3) (2 / 3)) p q := by
  rw [exists_isPriceEquilibrium_linear_iff one_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- With linear costs, stations at `1 / 3` and `2 / 3`, and the prices `1`, a provider earns
`1 / 2`. But the price `3 / 5` gives this provider all users, and so `3 / 5`. -/
theorem undercut_at_thirds :
    1 * marketShare (fun d => 1 * d) (1 / 3) (2 / 3) 1 1 = 1 / 2 ∧
      3 / 5 * marketShare (fun d => 1 * d) (1 / 3) (2 / 3) (3 / 5) 1 = 3 / 5 := by
  constructor <;>
  · rw [marketShare_linear one_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end

end GameTheoryLib.Examples.TwoStations
