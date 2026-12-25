import KSums.Boxes
import KSums.Half
import KSums.RunC090
import KSums.RunC091
import KSums.RunC092
import KSums.RunC093
import KSums.RunC094
import KSums.RunC095
import KSums.RunC096
import KSums.TreeC09

/-! # Box C09, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC09 : Runs tabC09 bdC09 brC09 10 where
  half := halfC09
  bd := bdcheckC09
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC09⟩
  small := smallC09
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC091⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC092⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC093⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC094⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC095⟩
    exact ⟨100, 17, by omega, by omega, rowsC096⟩
  len := lenC09
  cant := cantC09
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC09⟩
  fits := fitsC09
  pos := posC09

/-- Biases, target, source bound, star and triple zone of box C09. -/
noncomputable def boxC09 : Box := ⟨147 / 500, 297 / 1000, 29700001 / 100000000, 1 / 4, 1631 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[147 / 500, 297 / 1000]`.** -/
theorem boxC09_ok : boxC09.Ok :=
  runsC09.boxOk (C := scC09) (X := boxC09) rfl (5281 / 12500) (64999 / 100000) (1 / 100000000) (by norm_num [boxC09]) (by norm_num [boxC09]) rfl (by norm_num [boxC09])
    (by norm_num [boxC09, tabC09, scC09, SS]) (by norm_num [boxC09, tabC09, scC09, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC09] at h2; linarith))
    (by norm_num [boxC09]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC09]) (by norm_num) (by norm_num [boxC09])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC09])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC09]) p h)
    (by norm_num [boxC09, tabC09, scC09, SS]) (by norm_num [boxC09, tabC09, scC09, SS]) (Or.inl rfl) topC09 searchC09

end KSums
