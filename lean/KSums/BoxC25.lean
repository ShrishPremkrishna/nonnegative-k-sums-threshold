import KSums.Boxes
import KSums.BoxS07
import KSums.RunC250
import KSums.RunC251
import KSums.RunC252
import KSums.RunC253
import KSums.RunC254
import KSums.RunC255
import KSums.RunC256
import KSums.RunC257
import KSums.RunC258
import KSums.RunC259
import KSums.RunC2510
import KSums.TreeC25

/-! # Box C25, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC25 : Runs tabC25 bdC25 brC25 10 where
  half := halfC25
  bd := bdcheckC25
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC25⟩
  small := smallC25
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC251⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC252⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC253⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC254⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC255⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC256⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC257⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC258⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC259⟩
    exact ⟨108, 9, by omega, by omega, rowsC2510⟩
  len := lenC25
  cant := cantC25
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC25⟩
  fits := fitsC25
  pos := posC25

/-- Biases, target, source bound, star and triple zone of box C25. -/
noncomputable def boxC25 : Box := ⟨331 / 1000, 1 / 3, 3742729 / 12500000, 6 / 25, 2201 / 10000, 511 / 10000⟩

/-- **Everything that `Cover` asks of the box `[331 / 1000, 1 / 3]`.** -/
theorem boxC25_ok : boxC25.Ok :=
  runsC25.boxOkStar (C := scC25) (X := boxC25) rfl (1 / 100000000) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25])
    (by norm_num [boxC25, tabC25, scC25, SS]) (by norm_num [boxC25, tabC25, scC25, SS])
    (fun b _ h1 h2 => sourceS07 b (by norm_num [boxC25] at h1; linarith) (by norm_num [boxC25] at h2; linarith))
    (starOK_above (b₁ := 331 / 669) (A := 28029 / 100000) (B := 1 / 2) (β := 52943 / 100000) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]))
    (tripleOK_of (B := 1 / 2) (x := 40423 / 20000) (β := 17771 / 12500) (u₁ := 93613 / 1000000) (m := 80717 / 500000) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]) (by norm_num [boxC25]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC25]) p h (h2.trans (by norm_num [boxC25])))
    (by norm_num [boxC25, tabC25, scC25, SS]) (by norm_num [boxC25, tabC25, scC25, SS]) (Or.inr (by norm_num [boxC25, scC25])) topC25 searchC25

end KSums
