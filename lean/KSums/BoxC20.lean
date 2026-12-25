import KSums.Boxes
import KSums.Half
import KSums.RunC200
import KSums.RunC201
import KSums.RunC202
import KSums.RunC203
import KSums.RunC204
import KSums.RunC205
import KSums.RunC206
import KSums.RunC207
import KSums.RunC208
import KSums.RunC209
import KSums.RunC2010
import KSums.TreeC20

/-! # Box C20, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC20 : Runs tabC20 bdC20 brC20 10 where
  half := halfC20
  bd := bdcheckC20
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC20⟩
  small := smallC20
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC201⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC202⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC203⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC204⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC205⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC206⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC207⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC208⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC209⟩
    exact ⟨108, 9, by omega, by omega, rowsC2010⟩
  len := lenC20
  cant := cantC20
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC20⟩
  fits := fitsC20
  pos := posC20

/-- Biases, target, source bound, star and triple zone of box C20. -/
noncomputable def boxC20 : Box := ⟨159 / 500, 8 / 25, 15860729 / 50000000, 1 / 4, 283 / 5000, 81 / 2000⟩

/-- **Everything that `Cover` asks of the box `[159 / 500, 8 / 25]`.** -/
theorem boxC20_ok : boxC20.Ok :=
  runsC20.boxOkStar (C := scC20) (X := boxC20) rfl (1 / 100000000) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20])
    (by norm_num [boxC20, tabC20, scC20, SS]) (by norm_num [boxC20, tabC20, scC20, SS])
    (fun b _ h1 h2 => half_all b (by norm_num [boxC20] at h1; linarith) (by norm_num [boxC20] at h2; linarith))
    (starOK_above (b₁ := 159 / 341) (A := 44593 / 100000) (B := 47059 / 100000) (β := 33389 / 50000) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]))
    (tripleOK_of (B := 47059 / 100000) (x := 107233 / 50000) (β := 146447 / 100000) (u₁ := 39959 / 500000) (m := 66471 / 500000) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]) (by norm_num [boxC20]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC20]) p h (h2.trans (by norm_num [boxC20])))
    (by norm_num [boxC20, tabC20, scC20, SS]) (by norm_num [boxC20, tabC20, scC20, SS]) (Or.inr (by norm_num [boxC20, scC20])) topC20 searchC20

end KSums
