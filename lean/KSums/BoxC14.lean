import KSums.Boxes
import KSums.Half
import KSums.RunC140
import KSums.RunC141
import KSums.RunC142
import KSums.RunC143
import KSums.RunC144
import KSums.RunC145
import KSums.RunC146
import KSums.RunC147
import KSums.RunC148
import KSums.RunC149
import KSums.RunC1410
import KSums.TreeC14

/-! # Box C14, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC14 : Runs tabC14 bdC14 brC14 10 where
  half := halfC14
  bd := bdcheckC14
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC14⟩
  small := smallC14
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC141⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC142⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC143⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC144⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC145⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC146⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC147⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC148⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC149⟩
    exact ⟨108, 9, by omega, by omega, rowsC1410⟩
  len := lenC14
  cant := cantC14
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC14⟩
  fits := fitsC14
  pos := posC14

/-- Biases, target, source bound, star and triple zone of box C14. -/
noncomputable def boxC14 : Box := ⟨309 / 1000, 311 / 1000, 31100001 / 100000000, 1 / 4, 861 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[309 / 1000, 311 / 1000]`.** -/
theorem boxC14_ok : boxC14.Ok :=
  runsC14.boxOk (C := scC14) (X := boxC14) rfl (22569 / 50000) (13437 / 20000) (1 / 100000000) (by norm_num [boxC14]) (by norm_num [boxC14]) rfl (by norm_num [boxC14])
    (by norm_num [boxC14, tabC14, scC14, SS]) (by norm_num [boxC14, tabC14, scC14, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC14] at h2; linarith))
    (by norm_num [boxC14]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC14]) (by norm_num) (by norm_num [boxC14])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC14])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC14]) p h)
    (by norm_num [boxC14, tabC14, scC14, SS]) (by norm_num [boxC14, tabC14, scC14, SS]) (Or.inl rfl) topC14 searchC14

end KSums
