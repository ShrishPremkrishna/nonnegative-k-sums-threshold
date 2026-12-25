import KSums.Boxes
import KSums.RunS050
import KSums.RunS051
import KSums.RunS052
import KSums.RunS053
import KSums.TreeS05

/-! # Box S05, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS05 : Runs tabS05 bdS05 brS05 10 where
  half := halfS05
  bd := bdcheckS05
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS05⟩
  small := smallS05
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS051⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS052⟩
    exact ⟨40, 19, by omega, by omega, rowsS053⟩
  len := lenS05
  cant := cantS05
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS05⟩
  fits := fitsS05
  pos := posS05

/-- **Source box S05**: every signed sum at a bias in `[41 / 100, 11 / 25]` is nonnegative with probability at least `1/4`. -/
theorem sourceS05 (b : ℝ) (h1 : 41 / 100 ≤ b) (h2 : b ≤ 11 / 25) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  refine runsS05.source (C := scS05) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS05 searchS05 l
  all_goals norm_num [tabS05, scS05, SS]
  all_goals linarith

end KSums
