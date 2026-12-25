import KSums.Boxes
import KSums.Half
import KSums.RunC070
import KSums.RunC071
import KSums.RunC072
import KSums.RunC073
import KSums.RunC074
import KSums.RunC075
import KSums.RunC076
import KSums.TreeC07

/-! # Box C07, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC07 : Runs tabC07 bdC07 brC07 10 where
  half := halfC07
  bd := bdcheckC07
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC07⟩
  small := smallC07
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC071⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC072⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC073⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC074⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC075⟩
    exact ⟨100, 17, by omega, by omega, rowsC076⟩
  len := lenC07
  cant := cantC07
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC07⟩
  fits := fitsC07
  pos := posC07

/-- Biases, target, source bound, star and triple zone of box C07. -/
noncomputable def boxC07 : Box := ⟨143 / 500, 29 / 100, 29000001 / 100000000, 1 / 4, 1007 / 5000, -1⟩

/-- **Everything that `Cover` asks of the box `[143 / 500, 29 / 100]`.** -/
theorem boxC07_ok : boxC07.Ok :=
  runsC07.boxOk (C := scC07) (X := boxC07) rfl (20423 / 50000) (63911 / 100000) (1 / 100000000) (by norm_num [boxC07]) (by norm_num [boxC07]) rfl (by norm_num [boxC07])
    (by norm_num [boxC07, tabC07, scC07, SS]) (by norm_num [boxC07, tabC07, scC07, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC07] at h2; linarith))
    (by norm_num [boxC07]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC07]) (by norm_num) (by norm_num [boxC07])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC07])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC07]) p h)
    (by norm_num [boxC07, tabC07, scC07, SS]) (by norm_num [boxC07, tabC07, scC07, SS]) (Or.inl rfl) topC07 searchC07

end KSums
