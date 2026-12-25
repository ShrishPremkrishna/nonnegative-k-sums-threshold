import KSums.Boxes
import KSums.Half
import KSums.RunC170
import KSums.RunC171
import KSums.RunC172
import KSums.RunC173
import KSums.RunC174
import KSums.RunC175
import KSums.RunC176
import KSums.RunC177
import KSums.RunC178
import KSums.RunC179
import KSums.RunC1710
import KSums.TreeC17

/-! # Box C17, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC17 : Runs tabC17 bdC17 brC17 10 where
  half := halfC17
  bd := bdcheckC17
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC17⟩
  small := smallC17
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC171⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC172⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC173⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC174⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC175⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC176⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC177⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC178⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC179⟩
    exact ⟨108, 9, by omega, by omega, rowsC1710⟩
  len := lenC17
  cant := cantC17
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC17⟩
  fits := fitsC17
  pos := posC17

/-- Biases, target, source bound, star and triple zone of box C17. -/
noncomputable def boxC17 : Box := ⟨63 / 200, 79 / 250, 31600001 / 100000000, 1 / 4, 581 / 10000, 77 / 2000⟩

/-- **Everything that `Cover` asks of the box `[63 / 200, 79 / 250]`.** -/
theorem boxC17_ok : boxC17.Ok :=
  runsC17.boxOk (C := scC17) (X := boxC17) rfl (46199 / 100000) (6797 / 10000) (1 / 100000000) (by norm_num [boxC17]) (by norm_num [boxC17]) rfl (by norm_num [boxC17])
    (by norm_num [boxC17, tabC17, scC17, SS]) (by norm_num [boxC17, tabC17, scC17, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC17] at h2; linarith))
    (by norm_num [boxC17]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC17]) (by norm_num) (by norm_num [boxC17])
    (tripleOK_of (B := 46199 / 100000) (x := 217461 / 100000) (β := 73733 / 50000) (u₁ := 15451 / 200000) (m := 3163 / 25000) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]) (by norm_num [boxC17]))
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC17]) p h)
    (by norm_num [boxC17, tabC17, scC17, SS]) (by norm_num [boxC17, tabC17, scC17, SS]) (Or.inr (by norm_num [boxC17, scC17])) topC17 searchC17

end KSums
