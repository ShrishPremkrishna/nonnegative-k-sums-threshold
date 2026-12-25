import KSums.Boxes
import KSums.Half
import KSums.RunC080
import KSums.RunC081
import KSums.RunC082
import KSums.RunC083
import KSums.RunC084
import KSums.RunC085
import KSums.RunC086
import KSums.TreeC08

/-! # Box C08, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC08 : Runs tabC08 bdC08 brC08 10 where
  half := halfC08
  bd := bdcheckC08
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC08⟩
  small := smallC08
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC081⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC082⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC083⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC084⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC085⟩
    exact ⟨100, 17, by omega, by omega, rowsC086⟩
  len := lenC08
  cant := cantC08
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC08⟩
  fits := fitsC08
  pos := posC08

/-- Biases, target, source bound, star and triple zone of box C08. -/
noncomputable def boxC08 : Box := ⟨29 / 100, 147 / 500, 29400001 / 100000000, 1 / 4, 449 / 2500, -1⟩

/-- **Everything that `Cover` asks of the box `[29 / 100, 147 / 500]`.** -/
theorem boxC08_ok : boxC08.Ok :=
  runsC08.boxOk (C := scC08) (X := boxC08) rfl (10411 / 25000) (64533 / 100000) (1 / 100000000) (by norm_num [boxC08]) (by norm_num [boxC08]) rfl (by norm_num [boxC08])
    (by norm_num [boxC08, tabC08, scC08, SS]) (by norm_num [boxC08, tabC08, scC08, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC08] at h2; linarith))
    (by norm_num [boxC08]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC08]) (by norm_num) (by norm_num [boxC08])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC08])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC08]) p h)
    (by norm_num [boxC08, tabC08, scC08, SS]) (by norm_num [boxC08, tabC08, scC08, SS]) (Or.inl rfl) topC08 searchC08

end KSums
