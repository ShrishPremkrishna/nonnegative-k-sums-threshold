import KSums.Boxes
import KSums.RunS070
import KSums.RunS071
import KSums.RunS072
import KSums.RunS073
import KSums.TreeS07

/-! # Box S07, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS07 : Runs tabS07 bdS07 brS07 10 where
  half := halfS07
  bd := bdcheckS07
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS07⟩
  small := smallS07
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS071⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS072⟩
    exact ⟨40, 19, by omega, by omega, rowsS073⟩
  len := lenS07
  cant := cantS07
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS07⟩
  fits := fitsS07
  pos := posS07

/-- **Source box S07**: every signed sum at a bias in `[47 / 100, 1 / 2]` is nonnegative with probability at least `6/25`. -/
theorem sourceS07 (b : ℝ) (h1 : 47 / 100 ≤ b) (h2 : b ≤ 1 / 2) (l : List ℝ) : 6 / 25 ≤ pr b l 0 := by
  refine runsS07.source (C := scS07) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS07 searchS07 l
  all_goals norm_num [tabS07, scS07, SS]
  all_goals linarith

end KSums
