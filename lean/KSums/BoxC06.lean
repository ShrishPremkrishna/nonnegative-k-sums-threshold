import KSums.Boxes
import KSums.Half
import KSums.RunC060
import KSums.RunC061
import KSums.RunC062
import KSums.RunC063
import KSums.RunC064
import KSums.RunC065
import KSums.RunC066
import KSums.TreeC06

/-! # Box C06, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC06 : Runs tabC06 bdC06 brC06 10 where
  half := halfC06
  bd := bdcheckC06
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC06⟩
  small := smallC06
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC061⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC062⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC063⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC064⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC065⟩
    exact ⟨100, 17, by omega, by omega, rowsC066⟩
  len := lenC06
  cant := cantC06
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC06⟩
  fits := fitsC06
  pos := posC06

/-- Biases, target, source bound, star and triple zone of box C06. -/
noncomputable def boxC06 : Box := ⟨281 / 1000, 143 / 500, 28600001 / 100000000, 1 / 4, 1117 / 5000, -1⟩

/-- **Everything that `Cover` asks of the box `[281 / 1000, 143 / 500]`.** -/
theorem boxC06_ok : boxC06.Ok :=
  runsC06.boxOk (C := scC06) (X := boxC06) rfl (40057 / 100000) (63291 / 100000) (1 / 100000000) (by norm_num [boxC06]) (by norm_num [boxC06]) rfl (by norm_num [boxC06])
    (by norm_num [boxC06, tabC06, scC06, SS]) (by norm_num [boxC06, tabC06, scC06, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC06] at h2; linarith))
    (by norm_num [boxC06]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC06]) (by norm_num) (by norm_num [boxC06])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC06])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC06]) p h)
    (by norm_num [boxC06, tabC06, scC06, SS]) (by norm_num [boxC06, tabC06, scC06, SS]) (Or.inl rfl) topC06 searchC06

end KSums
