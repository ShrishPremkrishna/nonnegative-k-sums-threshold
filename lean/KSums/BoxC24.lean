import KSums.Boxes
import KSums.BoxS07
import KSums.RunC240
import KSums.RunC241
import KSums.RunC242
import KSums.RunC243
import KSums.RunC244
import KSums.RunC245
import KSums.RunC246
import KSums.RunC247
import KSums.RunC248
import KSums.RunC249
import KSums.RunC2410
import KSums.TreeC24

/-! # Box C24, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC24 : Runs tabC24 bdC24 brC24 10 where
  half := halfC24
  bd := bdcheckC24
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC24⟩
  small := smallC24
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC241⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC242⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC243⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC244⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC245⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC246⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC247⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC248⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC249⟩
    exact ⟨108, 9, by omega, by omega, rowsC2410⟩
  len := lenC24
  cant := cantC24
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC24⟩
  fits := fitsC24
  pos := posC24

/-- Biases, target, source bound, star and triple zone of box C24. -/
noncomputable def boxC24 : Box := ⟨163 / 500, 331 / 1000, 7654551 / 25000000, 6 / 25, 831 / 5000, 459 / 10000⟩

/-- **Everything that `Cover` asks of the box `[163 / 500, 331 / 1000]`.** -/
theorem boxC24_ok : boxC24.Ok :=
  runsC24.boxOkStar (C := scC24) (X := boxC24) rfl (1 / 100000000) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24])
    (by norm_num [boxC24, tabC24, scC24, SS]) (by norm_num [boxC24, tabC24, scC24, SS])
    (fun b _ h1 h2 => sourceS07 b (by norm_num [boxC24] at h1; linarith) (by norm_num [boxC24] at h2; linarith))
    (starOK_above (b₁ := 163 / 337) (A := 30677 / 100000) (B := 49477 / 100000) (β := 55387 / 100000) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]))
    (tripleOK_of (B := 49477 / 100000) (x := 206749 / 100000) (β := 35947 / 25000) (u₁ := 86673 / 1000000) (m := 75173 / 500000) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]) (by norm_num [boxC24]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC24]) p h (h2.trans (by norm_num [boxC24])))
    (by norm_num [boxC24, tabC24, scC24, SS]) (by norm_num [boxC24, tabC24, scC24, SS]) (Or.inr (by norm_num [boxC24, scC24])) topC24 searchC24

end KSums
