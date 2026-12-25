import KSums.Boxes
import KSums.Half
import KSums.RunC030
import KSums.RunC031
import KSums.RunC032
import KSums.RunC033
import KSums.RunC034
import KSums.RunC035
import KSums.RunC036
import KSums.TreeC03

/-! # Box C03, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC03 : Runs tabC03 bdC03 brC03 10 where
  half := halfC03
  bd := bdcheckC03
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC03⟩
  small := smallC03
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC031⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC032⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC033⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC034⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC035⟩
    exact ⟨100, 17, by omega, by omega, rowsC036⟩
  len := lenC03
  cant := cantC03
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC03⟩
  fits := fitsC03
  pos := posC03

/-- Biases, target, source bound, star and triple zone of box C03. -/
noncomputable def boxC03 : Box := ⟨33 / 125, 271 / 1000, 27100001 / 100000000, 1 / 4, 383 / 1250, -1⟩

/-- **Everything that `Cover` asks of the box `[33 / 125, 271 / 1000]`.** -/
theorem boxC03_ok : boxC03.Ok :=
  runsC03.boxOk (C := scC03) (X := boxC03) rfl (1487 / 4000) (15243 / 25000) (1 / 100000000) (by norm_num [boxC03]) (by norm_num [boxC03]) rfl (by norm_num [boxC03])
    (by norm_num [boxC03, tabC03, scC03, SS]) (by norm_num [boxC03, tabC03, scC03, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC03] at h2; linarith))
    (by norm_num [boxC03]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC03]) (by norm_num) (by norm_num [boxC03])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC03])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC03]) p h)
    (by norm_num [boxC03, tabC03, scC03, SS]) (by norm_num [boxC03, tabC03, scC03, SS]) (Or.inl rfl) topC03 searchC03

end KSums
