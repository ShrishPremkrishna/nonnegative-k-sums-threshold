import KSums.Boxes
import KSums.Half
import KSums.RunC190
import KSums.RunC191
import KSums.RunC192
import KSums.RunC193
import KSums.RunC194
import KSums.RunC195
import KSums.RunC196
import KSums.RunC197
import KSums.RunC198
import KSums.RunC199
import KSums.RunC1910
import KSums.TreeC19

/-! # Box C19, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC19 : Runs tabC19 bdC19 brC19 10 where
  half := halfC19
  bd := bdcheckC19
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC19⟩
  small := smallC19
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC191⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC192⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC193⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC194⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC195⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC196⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC197⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC198⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC199⟩
    exact ⟨108, 9, by omega, by omega, rowsC1910⟩
  len := lenC19
  cant := cantC19
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC19⟩
  fits := fitsC19
  pos := posC19

/-- Biases, target, source bound, star and triple zone of box C19. -/
noncomputable def boxC19 : Box := ⟨1271 / 4000, 159 / 500, 6351271 / 20000000, 1 / 4, 517 / 10000, 409 / 10000⟩

/-- **Everything that `Cover` asks of the box `[1271 / 4000, 159 / 500]`.** -/
theorem boxC19_ok : boxC19.Ok :=
  runsC19.boxOkStar (C := scC19) (X := boxC19) rfl (1 / 100000000) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19])
    (by norm_num [boxC19, tabC19, scC19, SS]) (by norm_num [boxC19, tabC19, scC19, SS])
    (fun b _ h1 h2 => half_all b (by norm_num [boxC19] at h1; linarith) (by norm_num [boxC19] at h2; linarith))
    (starOK_above (b₁ := 1271 / 2729) (A := 23023 / 50000) (B := 11657 / 25000) (β := 33929 / 50000) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]))
    (tripleOK_of (B := 11657 / 25000) (x := 214713 / 100000) (β := 146531 / 100000) (u₁ := 80729 / 1000000) (m := 26481 / 200000) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]) (by norm_num [boxC19]))
    (by norm_num) (fun p h h2 => target_above (by norm_num [boxC19]) p h (h2.trans (by norm_num [boxC19])))
    (by norm_num [boxC19, tabC19, scC19, SS]) (by norm_num [boxC19, tabC19, scC19, SS]) (Or.inr (by norm_num [boxC19, scC19])) topC19 searchC19

end KSums
