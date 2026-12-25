import KSums.Boxes
import KSums.RunS010
import KSums.RunS011
import KSums.RunS012
import KSums.RunS013
import KSums.TreeS01

/-! # Box S01, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS01 : Runs tabS01 bdS01 brS01 10 where
  half := halfS01
  bd := bdcheckS01
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS01⟩
  small := smallS01
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS011⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS012⟩
    exact ⟨40, 19, by omega, by omega, rowsS013⟩
  len := lenS01
  cant := cantS01
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS01⟩
  fits := fitsS01
  pos := posS01

/-- **Source box S01**: every signed sum at a bias in `[1 / 3, 7 / 20]` is nonnegative with probability at least `1/4`. -/
theorem sourceS01 (b : ℝ) (h1 : 1 / 3 ≤ b) (h2 : b ≤ 7 / 20) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  refine runsS01.source (C := scS01) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS01 searchS01 l
  all_goals norm_num [tabS01, scS01, SS]
  all_goals linarith

end KSums
