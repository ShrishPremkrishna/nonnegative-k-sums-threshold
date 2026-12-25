import KSums.Boxes
import KSums.Half
import KSums.RunC010
import KSums.RunC011
import KSums.RunC012
import KSums.RunC013
import KSums.RunC014
import KSums.RunC015
import KSums.RunC016
import KSums.TreeC01

/-! # Box C01, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC01 : Runs tabC01 bdC01 brC01 10 where
  half := halfC01
  bd := bdcheckC01
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC01⟩
  small := smallC01
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC011⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC012⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC013⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC014⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC015⟩
    exact ⟨100, 17, by omega, by omega, rowsC016⟩
  len := lenC01
  cant := cantC01
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC01⟩
  fits := fitsC01
  pos := posC01

/-- Biases, target, source bound, star and triple zone of box C01. -/
noncomputable def boxC01 : Box := ⟨1 / 4, 32 / 125, 25600001 / 100000000, 1 / 4, 3919 / 10000, -1⟩

/-- **Everything that `Cover` asks of the box `[1 / 4, 32 / 125]`.** -/
theorem boxC01_ok : boxC01.Ok :=
  runsC01.boxOk (C := scC01) (X := boxC01) rfl (34409 / 100000) (2933 / 5000) (1 / 100000000) (by norm_num [boxC01]) (by norm_num [boxC01]) rfl (by norm_num [boxC01])
    (by norm_num [boxC01, tabC01, scC01, SS]) (by norm_num [boxC01, tabC01, scC01, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC01] at h2; linarith))
    (by norm_num [boxC01]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC01]) (by norm_num) (by norm_num [boxC01])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC01])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC01]) p h)
    (by norm_num [boxC01, tabC01, scC01, SS]) (by norm_num [boxC01, tabC01, scC01, SS]) (Or.inl rfl) topC01 searchC01

end KSums
