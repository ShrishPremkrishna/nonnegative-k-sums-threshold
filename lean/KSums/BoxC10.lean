import KSums.Boxes
import KSums.Half
import KSums.RunC100
import KSums.RunC101
import KSums.RunC102
import KSums.RunC103
import KSums.RunC104
import KSums.RunC105
import KSums.RunC106
import KSums.TreeC10

/-! # Box C10, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC10 : Runs tabC10 bdC10 brC10 10 where
  half := halfC10
  bd := bdcheckC10
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC10⟩
  small := smallC10
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC101⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC102⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC103⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC104⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC105⟩
    exact ⟨100, 17, by omega, by omega, rowsC106⟩
  len := lenC10
  cant := cantC10
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC10⟩
  fits := fitsC10
  pos := posC10

/-- Biases, target, source bound, star and triple zone of box C10. -/
noncomputable def boxC10 : Box := ⟨297 / 1000, 299 / 1000, 29900001 / 100000000, 1 / 4, 761 / 5000, -1⟩

/-- **Everything that `Cover` asks of the box `[297 / 1000, 299 / 1000]`.** -/
theorem boxC10_ok : boxC10.Ok :=
  runsC10.boxOk (C := scC10) (X := boxC10) rfl (21327 / 50000) (65311 / 100000) (1 / 100000000) (by norm_num [boxC10]) (by norm_num [boxC10]) rfl (by norm_num [boxC10])
    (by norm_num [boxC10, tabC10, scC10, SS]) (by norm_num [boxC10, tabC10, scC10, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC10] at h2; linarith))
    (by norm_num [boxC10]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC10]) (by norm_num) (by norm_num [boxC10])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC10])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC10]) p h)
    (by norm_num [boxC10, tabC10, scC10, SS]) (by norm_num [boxC10, tabC10, scC10, SS]) (Or.inl rfl) topC10 searchC10

end KSums
