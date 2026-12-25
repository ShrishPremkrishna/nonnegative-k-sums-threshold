import KSums.Boxes
import KSums.RunS030
import KSums.RunS031
import KSums.RunS032
import KSums.RunS033
import KSums.TreeS03

/-! # Box S03, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS03 : Runs tabS03 bdS03 brS03 10 where
  half := halfS03
  bd := bdcheckS03
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS03⟩
  small := smallS03
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS031⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS032⟩
    exact ⟨40, 19, by omega, by omega, rowsS033⟩
  len := lenS03
  cant := cantS03
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS03⟩
  fits := fitsS03
  pos := posS03

/-- **Source box S03**: every signed sum at a bias in `[37 / 100, 39 / 100]` is nonnegative with probability at least `1/4`. -/
theorem sourceS03 (b : ℝ) (h1 : 37 / 100 ≤ b) (h2 : b ≤ 39 / 100) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  refine runsS03.source (C := scS03) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS03 searchS03 l
  all_goals norm_num [tabS03, scS03, SS]
  all_goals linarith

end KSums
