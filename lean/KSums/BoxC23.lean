import KSums.Boxes
import KSums.BoxS07
import KSums.RunC230
import KSums.RunC231
import KSums.RunC232
import KSums.RunC233
import KSums.RunC234
import KSums.RunC235
import KSums.RunC236
import KSums.RunC237
import KSums.RunC238
import KSums.RunC239
import KSums.RunC2310
import KSums.TreeC23

/-! # Box C23, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC23 : Runs tabC23 bdC23 brC23 10 where
  half := halfC23
  bd := bdcheckC23
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC23⟩
  small := smallC23
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC231⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC232⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC233⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC234⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC235⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC236⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC237⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC238⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC239⟩
    exact ⟨108, 9, by omega, by omega, rowsC2310⟩
  len := lenC23
  cant := cantC23
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC23⟩
  fits := fitsC23
  pos := posC23

/-- Biases, target, source bound, star and triple zone of box C23. -/
noncomputable def boxC23 : Box := ⟨13 / 40, 163 / 500, 30754689 / 100000000, 6 / 25, 1613 / 10000, 233 / 5000⟩

/-- **Everything that `Cover` asks of the box `[13 / 40, 163 / 500]`.** -/
theorem boxC23_ok : boxC23.Ok :=
  runsC23.boxOkStar (C := scC23) (X := boxC23) rfl (1 / 100000000) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23])
    (by norm_num [boxC23, tabC23, scC23, SS]) (by norm_num [boxC23, tabC23, scC23, SS])
    (fun b _ h1 h2 => sourceS07 b (by norm_num [boxC23] at h1; linarith) (by norm_num [boxC23] at h2; linarith))
    (starOK_above (b₁ := 13 / 27) (A := 32119 / 100000) (B := 3023 / 6250) (β := 28337 / 50000) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]))
    (tripleOK_of (B := 3023 / 6250) (x := 207693 / 100000) (β := 36029 / 25000) (u₁ := 22061 / 250000) (m := 37037 / 250000) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]) (by norm_num [boxC23]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC23]) p h (h2.trans (by norm_num [boxC23])))
    (by norm_num [boxC23, tabC23, scC23, SS]) (by norm_num [boxC23, tabC23, scC23, SS]) (Or.inr (by norm_num [boxC23, scC23])) topC23 searchC23

end KSums
