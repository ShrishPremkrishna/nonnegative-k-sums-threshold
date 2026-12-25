import KSums.Boxes
import KSums.Half
import KSums.RunC040
import KSums.RunC041
import KSums.RunC042
import KSums.RunC043
import KSums.RunC044
import KSums.RunC045
import KSums.RunC046
import KSums.TreeC04

/-! # Box C04, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC04 : Runs tabC04 bdC04 brC04 10 where
  half := halfC04
  bd := bdcheckC04
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC04⟩
  small := smallC04
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC041⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC042⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC043⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC044⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC045⟩
    exact ⟨100, 17, by omega, by omega, rowsC046⟩
  len := lenC04
  cant := cantC04
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC04⟩
  fits := fitsC04
  pos := posC04

/-- Biases, target, source bound, star and triple zone of box C04. -/
noncomputable def boxC04 : Box := ⟨271 / 1000, 277 / 1000, 27700001 / 100000000, 1 / 4, 273 / 1000, -1⟩

/-- **Everything that `Cover` asks of the box `[271 / 1000, 277 / 1000]`.** -/
theorem boxC04_ok : boxC04.Ok :=
  runsC04.boxOk (C := scC04) (X := boxC04) rfl (38313 / 100000) (30949 / 50000) (1 / 100000000) (by norm_num [boxC04]) (by norm_num [boxC04]) rfl (by norm_num [boxC04])
    (by norm_num [boxC04, tabC04, scC04, SS]) (by norm_num [boxC04, tabC04, scC04, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC04] at h2; linarith))
    (by norm_num [boxC04]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC04]) (by norm_num) (by norm_num [boxC04])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC04])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC04]) p h)
    (by norm_num [boxC04, tabC04, scC04, SS]) (by norm_num [boxC04, tabC04, scC04, SS]) (Or.inl rfl) topC04 searchC04

end KSums
