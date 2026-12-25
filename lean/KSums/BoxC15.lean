import KSums.Boxes
import KSums.Half
import KSums.RunC150
import KSums.RunC151
import KSums.RunC152
import KSums.RunC153
import KSums.RunC154
import KSums.RunC155
import KSums.RunC156
import KSums.RunC157
import KSums.RunC158
import KSums.RunC159
import KSums.RunC1510
import KSums.TreeC15

/-! # Box C15, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC15 : Runs tabC15 bdC15 brC15 10 where
  half := halfC15
  bd := bdcheckC15
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC15⟩
  small := smallC15
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC151⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC152⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC153⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC154⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC155⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC156⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC157⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC158⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC159⟩
    exact ⟨108, 9, by omega, by omega, rowsC1510⟩
  len := lenC15
  cant := cantC15
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC15⟩
  fits := fitsC15
  pos := posC15

/-- Biases, target, source bound, star and triple zone of box C15. -/
noncomputable def boxC15 : Box := ⟨311 / 1000, 313 / 1000, 31300001 / 100000000, 1 / 4, 749 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[311 / 1000, 313 / 1000]`.** -/
theorem boxC15_ok : boxC15.Ok :=
  runsC15.boxOk (C := scC15) (X := boxC15) rfl (45561 / 100000) (67499 / 100000) (1 / 100000000) (by norm_num [boxC15]) (by norm_num [boxC15]) rfl (by norm_num [boxC15])
    (by norm_num [boxC15, tabC15, scC15, SS]) (by norm_num [boxC15, tabC15, scC15, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC15] at h2; linarith))
    (by norm_num [boxC15]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC15]) (by norm_num) (by norm_num [boxC15])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC15])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC15]) p h)
    (by norm_num [boxC15, tabC15, scC15, SS]) (by norm_num [boxC15, tabC15, scC15, SS]) (Or.inl rfl) topC15 searchC15

end KSums
