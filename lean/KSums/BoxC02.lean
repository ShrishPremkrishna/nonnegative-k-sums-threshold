import KSums.Boxes
import KSums.Half
import KSums.RunC020
import KSums.RunC021
import KSums.RunC022
import KSums.RunC023
import KSums.RunC024
import KSums.RunC025
import KSums.RunC026
import KSums.TreeC02

/-! # Box C02, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC02 : Runs tabC02 bdC02 brC02 10 where
  half := halfC02
  bd := bdcheckC02
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC02⟩
  small := smallC02
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC021⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC022⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC023⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC024⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC025⟩
    exact ⟨100, 17, by omega, by omega, rowsC026⟩
  len := lenC02
  cant := cantC02
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC02⟩
  fits := fitsC02
  pos := posC02

/-- Biases, target, source bound, star and triple zone of box C02. -/
noncomputable def boxC02 : Box := ⟨32 / 125, 33 / 125, 26400001 / 100000000, 1 / 4, 3459 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[32 / 125, 33 / 125]`.** -/
theorem boxC02_ok : boxC02.Ok :=
  runsC02.boxOk (C := scC02) (X := boxC02) rfl (3587 / 10000) (14973 / 25000) (1 / 100000000) (by norm_num [boxC02]) (by norm_num [boxC02]) rfl (by norm_num [boxC02])
    (by norm_num [boxC02, tabC02, scC02, SS]) (by norm_num [boxC02, tabC02, scC02, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC02] at h2; linarith))
    (by norm_num [boxC02]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC02]) (by norm_num) (by norm_num [boxC02])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC02])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC02]) p h)
    (by norm_num [boxC02, tabC02, scC02, SS]) (by norm_num [boxC02, tabC02, scC02, SS]) (Or.inl rfl) topC02 searchC02

end KSums
