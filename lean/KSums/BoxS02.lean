import KSums.Boxes
import KSums.RunS020
import KSums.RunS021
import KSums.RunS022
import KSums.RunS023
import KSums.TreeS02

/-! # Box S02, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS02 : Runs tabS02 bdS02 brS02 10 where
  half := halfS02
  bd := bdcheckS02
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS02⟩
  small := smallS02
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS021⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS022⟩
    exact ⟨40, 19, by omega, by omega, rowsS023⟩
  len := lenS02
  cant := cantS02
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS02⟩
  fits := fitsS02
  pos := posS02

/-- **Source box S02**: every signed sum at a bias in `[7 / 20, 37 / 100]` is nonnegative with probability at least `1/4`. -/
theorem sourceS02 (b : ℝ) (h1 : 7 / 20 ≤ b) (h2 : b ≤ 37 / 100) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  refine runsS02.source (C := scS02) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS02 searchS02 l
  all_goals norm_num [tabS02, scS02, SS]
  all_goals linarith

end KSums
