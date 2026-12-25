import KSums.Boxes
import KSums.Half
import KSums.RunC180
import KSums.RunC181
import KSums.RunC182
import KSums.RunC183
import KSums.RunC184
import KSums.RunC185
import KSums.RunC186
import KSums.RunC187
import KSums.RunC188
import KSums.RunC189
import KSums.RunC1810
import KSums.TreeC18

/-! # Box C18, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC18 : Runs tabC18 bdC18 brC18 10 where
  half := halfC18
  bd := bdcheckC18
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC18⟩
  small := smallC18
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC181⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC182⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC183⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC184⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC185⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC186⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC187⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC188⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC189⟩
    exact ⟨108, 9, by omega, by omega, rowsC1810⟩
  len := lenC18
  cant := cantC18
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC18⟩
  fits := fitsC18
  pos := posC18

/-- Biases, target, source bound, star and triple zone of box C18. -/
noncomputable def boxC18 : Box := ⟨79 / 250, 1271 / 4000, 15883611 / 50000000, 1 / 4, 483 / 10000, 39 / 1000⟩

/-- **Everything that `Cover` asks of the box `[79 / 250, 1271 / 4000]`.** -/
theorem boxC18_ok : boxC18.Ok :=
  runsC18.boxOk (C := scC18) (X := boxC18) rfl (23287 / 50000) (34123 / 50000) (1 / 100000000) (by norm_num [boxC18]) (by norm_num [boxC18]) rfl (by norm_num [boxC18])
    (by norm_num [boxC18, tabC18, scC18, SS]) (by norm_num [boxC18, tabC18, scC18, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC18] at h2; linarith))
    (by norm_num [boxC18]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC18]) (by norm_num) (by norm_num [boxC18])
    (tripleOK_of (B := 23287 / 50000) (x := 27057 / 12500) (β := 1177 / 800) (u₁ := 77847 / 1000000) (m := 64327 / 500000) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]) (by norm_num [boxC18]))
    (by norm_num) (fun p _ h => target_cross (c := 31767221 / 100000000) (by norm_num [boxC18]) (by norm_num [boxC18]) p (h.trans (by norm_num [boxC18])))
    (by norm_num [boxC18, tabC18, scC18, SS]) (by norm_num [boxC18, tabC18, scC18, SS]) (Or.inr (by norm_num [boxC18, scC18])) topC18 searchC18

end KSums
