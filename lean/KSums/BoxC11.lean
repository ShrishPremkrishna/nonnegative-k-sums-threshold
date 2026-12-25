import KSums.Boxes
import KSums.Half
import KSums.RunC110
import KSums.RunC111
import KSums.RunC112
import KSums.RunC113
import KSums.RunC114
import KSums.RunC115
import KSums.RunC116
import KSums.RunC117
import KSums.RunC118
import KSums.RunC119
import KSums.RunC1110
import KSums.TreeC11

/-! # Box C11, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC11 : Runs tabC11 bdC11 brC11 10 where
  half := halfC11
  bd := bdcheckC11
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC11⟩
  small := smallC11
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC111⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC112⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC113⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC114⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC115⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC116⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC117⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC118⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC119⟩
    exact ⟨108, 9, by omega, by omega, rowsC1110⟩
  len := lenC11
  cant := cantC11
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC11⟩
  fits := fitsC11
  pos := posC11

/-- Biases, target, source bound, star and triple zone of box C11. -/
noncomputable def boxC11 : Box := ⟨299 / 1000, 38 / 125, 30400001 / 100000000, 1 / 4, 1247 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[299 / 1000, 38 / 125]`.** -/
theorem boxC11_ok : boxC11.Ok :=
  runsC11.boxOk (C := scC11) (X := boxC11) rfl (43679 / 100000) (66091 / 100000) (1 / 100000000) (by norm_num [boxC11]) (by norm_num [boxC11]) rfl (by norm_num [boxC11])
    (by norm_num [boxC11, tabC11, scC11, SS]) (by norm_num [boxC11, tabC11, scC11, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC11] at h2; linarith))
    (by norm_num [boxC11]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC11]) (by norm_num) (by norm_num [boxC11])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC11])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC11]) p h)
    (by norm_num [boxC11, tabC11, scC11, SS]) (by norm_num [boxC11, tabC11, scC11, SS]) (Or.inl rfl) topC11 searchC11

end KSums
