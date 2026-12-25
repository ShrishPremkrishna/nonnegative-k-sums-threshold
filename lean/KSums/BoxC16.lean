import KSums.Boxes
import KSums.Half
import KSums.RunC160
import KSums.RunC161
import KSums.RunC162
import KSums.RunC163
import KSums.RunC164
import KSums.RunC165
import KSums.RunC166
import KSums.RunC167
import KSums.RunC168
import KSums.RunC169
import KSums.RunC1610
import KSums.TreeC16

/-! # Box C16, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC16 : Runs tabC16 bdC16 brC16 10 where
  half := halfC16
  bd := bdcheckC16
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC16⟩
  small := smallC16
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC161⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC162⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC163⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC164⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC165⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC166⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC167⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC168⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC169⟩
    exact ⟨108, 9, by omega, by omega, rowsC1610⟩
  len := lenC16
  cant := cantC16
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC16⟩
  fits := fitsC16
  pos := posC16

/-- Biases, target, source bound, star and triple zone of box C16. -/
noncomputable def boxC16 : Box := ⟨313 / 1000, 63 / 200, 31500001 / 100000000, 1 / 4, 637 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[313 / 1000, 63 / 200]`.** -/
theorem boxC16_ok : boxC16.Ok :=
  runsC16.boxOk (C := scC16) (X := boxC16) rfl (22993 / 50000) (67813 / 100000) (1 / 100000000) (by norm_num [boxC16]) (by norm_num [boxC16]) rfl (by norm_num [boxC16])
    (by norm_num [boxC16, tabC16, scC16, SS]) (by norm_num [boxC16, tabC16, scC16, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC16] at h2; linarith))
    (by norm_num [boxC16]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC16]) (by norm_num) (by norm_num [boxC16])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC16])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC16]) p h)
    (by norm_num [boxC16, tabC16, scC16, SS]) (by norm_num [boxC16, tabC16, scC16, SS]) (Or.inl rfl) topC16 searchC16

end KSums
