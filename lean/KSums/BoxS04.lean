import KSums.Boxes
import KSums.RunS040
import KSums.RunS041
import KSums.RunS042
import KSums.RunS043
import KSums.TreeS04

/-! # Box S04, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS04 : Runs tabS04 bdS04 brS04 10 where
  half := halfS04
  bd := bdcheckS04
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS04⟩
  small := smallS04
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS041⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS042⟩
    exact ⟨40, 19, by omega, by omega, rowsS043⟩
  len := lenS04
  cant := cantS04
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS04⟩
  fits := fitsS04
  pos := posS04

/-- **Source box S04**: every signed sum at a bias in `[39 / 100, 41 / 100]` is nonnegative with probability at least `1/4`. -/
theorem sourceS04 (b : ℝ) (h1 : 39 / 100 ≤ b) (h2 : b ≤ 41 / 100) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  refine runsS04.source (C := scS04) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS04 searchS04 l
  all_goals norm_num [tabS04, scS04, SS]
  all_goals linarith

end KSums
