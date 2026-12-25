import KSums.Boxes
import KSums.RunS060
import KSums.RunS061
import KSums.RunS062
import KSums.RunS063
import KSums.TreeS06

/-! # Box S06, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsS06 : Runs tabS06 bdS06 brS06 10 where
  half := halfS06
  bd := bdcheckS06
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS06⟩
  small := smallS06
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS061⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS062⟩
    exact ⟨40, 19, by omega, by omega, rowsS063⟩
  len := lenS06
  cant := cantS06
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS06⟩
  fits := fitsS06
  pos := posS06

/-- **Source box S06**: every signed sum at a bias in `[11 / 25, 2353 / 5000]` is nonnegative with probability at least `1/4`. -/
theorem sourceS06 (b : ℝ) (h1 : 11 / 25 ≤ b) (h2 : b ≤ 2353 / 5000) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  refine runsS06.source (C := scS06) rfl ?_ ?_ (by linarith) (by linarith) ?_ (by linarith) rfl rfl topS06 searchS06 l
  all_goals norm_num [tabS06, scS06, SS]
  all_goals linarith

end KSums
