import KSums.Boxes
import KSums.Half
import KSums.RunC120
import KSums.RunC121
import KSums.RunC122
import KSums.RunC123
import KSums.RunC124
import KSums.RunC125
import KSums.RunC126
import KSums.RunC127
import KSums.RunC128
import KSums.RunC129
import KSums.RunC1210
import KSums.TreeC12

/-! # Box C12, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC12 : Runs tabC12 bdC12 brC12 10 where
  half := halfC12
  bd := bdcheckC12
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC12⟩
  small := smallC12
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 12 with h | h
    · exact ⟨0, 12, by omega, by omega, rowsC121⟩
    rcases Nat.lt_or_ge k 24 with h | h
    · exact ⟨12, 12, by omega, by omega, rowsC122⟩
    rcases Nat.lt_or_ge k 36 with h | h
    · exact ⟨24, 12, by omega, by omega, rowsC123⟩
    rcases Nat.lt_or_ge k 48 with h | h
    · exact ⟨36, 12, by omega, by omega, rowsC124⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨48, 12, by omega, by omega, rowsC125⟩
    rcases Nat.lt_or_ge k 72 with h | h
    · exact ⟨60, 12, by omega, by omega, rowsC126⟩
    rcases Nat.lt_or_ge k 84 with h | h
    · exact ⟨72, 12, by omega, by omega, rowsC127⟩
    rcases Nat.lt_or_ge k 96 with h | h
    · exact ⟨84, 12, by omega, by omega, rowsC128⟩
    rcases Nat.lt_or_ge k 108 with h | h
    · exact ⟨96, 12, by omega, by omega, rowsC129⟩
    exact ⟨108, 9, by omega, by omega, rowsC1210⟩
  len := lenC12
  cant := cantC12
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC12⟩
  fits := fitsC12
  pos := posC12

/-- Biases, target, source bound, star and triple zone of box C12. -/
noncomputable def boxC12 : Box := ⟨38 / 125, 307 / 1000, 30700001 / 100000000, 1 / 4, 541 / 5000, -1⟩

/-- **Everything that `Cover` asks of the box `[38 / 125, 307 / 1000]`.** -/
theorem boxC12_ok : boxC12.Ok :=
  runsC12.boxOk (C := scC12) (X := boxC12) rfl (44301 / 100000) (66559 / 100000) (1 / 100000000) (by norm_num [boxC12]) (by norm_num [boxC12]) rfl (by norm_num [boxC12])
    (by norm_num [boxC12, tabC12, scC12, SS]) (by norm_num [boxC12, tabC12, scC12, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC12] at h2; linarith))
    (by norm_num [boxC12]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC12]) (by norm_num) (by norm_num [boxC12])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC12])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC12]) p h)
    (by norm_num [boxC12, tabC12, scC12, SS]) (by norm_num [boxC12, tabC12, scC12, SS]) (Or.inl rfl) topC12 searchC12

end KSums
