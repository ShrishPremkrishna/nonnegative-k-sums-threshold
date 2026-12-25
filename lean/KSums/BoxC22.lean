import KSums.Boxes
import KSums.BoxS07
import KSums.RunC220
import KSums.RunC221
import KSums.RunC222
import KSums.RunC223
import KSums.RunC224
import KSums.RunC225
import KSums.RunC226
import KSums.RunC227
import KSums.RunC228
import KSums.RunC229
import KSums.RunC2210
import KSums.TreeC22

/-! # Box C22, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC22 : Runs tabC22 bdC22 brC22 10 where
  half := halfC22
  bd := bdcheckC22
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC22⟩
  small := smallC22
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC221⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC222⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC223⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC224⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC225⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC226⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC227⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC228⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC229⟩
    exact ⟨108, 9, by omega, by omega, rowsC2210⟩
  len := lenC22
  cant := cantC22
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC22⟩
  fits := fitsC22
  pos := posC22

/-- Biases, target, source bound, star and triple zone of box C22. -/
noncomputable def boxC22 : Box := ⟨161 / 500, 13 / 40, 31166577 / 100000000, 6 / 25, 239 / 2000, 217 / 5000⟩

/-- **Everything that `Cover` asks of the box `[161 / 500, 13 / 40]`.** -/
theorem boxC22_ok : boxC22.Ok :=
  runsC22.boxOkStar (C := scC22) (X := boxC22) rfl (1 / 100000000) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22])
    (by norm_num [boxC22, tabC22, scC22, SS]) (by norm_num [boxC22, tabC22, scC22, SS])
    (fun b _ h1 h2 => sourceS07 b (by norm_num [boxC22] at h1; linarith) (by norm_num [boxC22] at h2; linarith))
    (starOK_above (b₁ := 161 / 339) (A := 17369 / 50000) (B := 48149 / 100000) (β := 58939 / 100000) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]))
    (tripleOK_of (B := 48149 / 100000) (x := 1316 / 625) (β := 145107 / 100000) (u₁ := 20933 / 250000) (m := 17699 / 125000) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]) (by norm_num [boxC22]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC22]) p h (h2.trans (by norm_num [boxC22])))
    (by norm_num [boxC22, tabC22, scC22, SS]) (by norm_num [boxC22, tabC22, scC22, SS]) (Or.inr (by norm_num [boxC22, scC22])) topC22 searchC22

end KSums
