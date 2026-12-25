import KSums.Boxes
import KSums.Half
import KSums.RunC130
import KSums.RunC131
import KSums.RunC132
import KSums.RunC133
import KSums.RunC134
import KSums.RunC135
import KSums.RunC136
import KSums.RunC137
import KSums.RunC138
import KSums.RunC139
import KSums.RunC1310
import KSums.TreeC13

/-! # Box C13, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC13 : Runs tabC13 bdC13 brC13 10 where
  half := halfC13
  bd := bdcheckC13
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC13⟩
  small := smallC13
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC131⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC132⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC133⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC134⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC135⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC136⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC137⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC138⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC139⟩
    exact ⟨108, 9, by omega, by omega, rowsC1310⟩
  len := lenC13
  cant := cantC13
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC13⟩
  fits := fitsC13
  pos := posC13

/-- Biases, target, source bound, star and triple zone of box C13. -/
noncomputable def boxC13 : Box := ⟨307 / 1000, 309 / 1000, 30900001 / 100000000, 1 / 4, 971 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[307 / 1000, 309 / 1000]`.** -/
theorem boxC13_ok : boxC13.Ok :=
  runsC13.boxOk (C := scC13) (X := boxC13) rfl (22359 / 50000) (8359 / 12500) (1 / 100000000) (by norm_num [boxC13]) (by norm_num [boxC13]) rfl (by norm_num [boxC13])
    (by norm_num [boxC13, tabC13, scC13, SS]) (by norm_num [boxC13, tabC13, scC13, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC13] at h2; linarith))
    (by norm_num [boxC13]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC13]) (by norm_num) (by norm_num [boxC13])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC13])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC13]) p h)
    (by norm_num [boxC13, tabC13, scC13, SS]) (by norm_num [boxC13, tabC13, scC13, SS]) (Or.inl rfl) topC13 searchC13

end KSums
