import KSums.Boxes
import KSums.BoxS07
import KSums.RunC210
import KSums.RunC211
import KSums.RunC212
import KSums.RunC213
import KSums.RunC214
import KSums.RunC215
import KSums.RunC216
import KSums.RunC217
import KSums.RunC218
import KSums.RunC219
import KSums.RunC2110
import KSums.TreeC21

/-! # Box C21, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC21 : Runs tabC21 bdC21 brC21 10 where
  half := halfC21
  bd := bdcheckC21
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC21⟩
  small := smallC21
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC211⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC212⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC213⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC214⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC215⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC216⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC217⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC218⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC219⟩
    exact ⟨108, 9, by omega, by omega, rowsC2110⟩
  len := lenC21
  cant := cantC21
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC21⟩
  fits := fitsC21
  pos := posC21

/-- Biases, target, source bound, star and triple zone of box C21. -/
noncomputable def boxC21 : Box := ⟨8 / 25, 161 / 500, 31443201 / 100000000, 6 / 25, 887 / 10000, 421 / 10000⟩

/-- **Everything that `Cover` asks of the box `[8 / 25, 161 / 500]`.** -/
theorem boxC21_ok : boxC21.Ok :=
  runsC21.boxOkStar (C := scC21) (X := boxC21) rfl (1 / 100000000) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21])
    (by norm_num [boxC21, tabC21, scC21, SS]) (by norm_num [boxC21, tabC21, scC21, SS])
    (fun b _ h1 h2 => sourceS07 b (by norm_num [boxC21] at h1; linarith) (by norm_num [boxC21] at h2; linarith))
    (starOK_above (b₁ := 8 / 17) (A := 9457 / 25000) (B := 47493 / 100000) (β := 12301 / 20000) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]))
    (tripleOK_of (B := 47493 / 100000) (x := 212501 / 100000) (β := 5831 / 4000) (u₁ := 82117 / 1000000) (m := 68627 / 500000) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]) (by norm_num [boxC21]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC21]) p h (h2.trans (by norm_num [boxC21])))
    (by norm_num [boxC21, tabC21, scC21, SS]) (by norm_num [boxC21, tabC21, scC21, SS]) (Or.inr (by norm_num [boxC21, scC21])) topC21 searchC21

end KSums
