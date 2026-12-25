import KSums.Boxes
import KSums.Half
import KSums.RunC050
import KSums.RunC051
import KSums.RunC052
import KSums.RunC053
import KSums.RunC054
import KSums.RunC055
import KSums.RunC056
import KSums.TreeC05

/-! # Box C05, written by `kernel2/mkbox.py` -/

namespace KSums

theorem runsC05 : Runs tabC05 bdC05 brC05 10 where
  half := halfC05
  bd := bdcheckC05
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC05⟩
  small := smallC05
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC051⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC052⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC053⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC054⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC055⟩
    exact ⟨100, 17, by omega, by omega, rowsC056⟩
  len := lenC05
  cant := cantC05
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC05⟩
  fits := fitsC05
  pos := posC05

/-- Biases, target, source bound, star and triple zone of box C05. -/
noncomputable def boxC05 : Box := ⟨277 / 1000, 281 / 1000, 28100001 / 100000000, 1 / 4, 627 / 2500, -1⟩

/-- **Everything that `Cover` asks of the box `[277 / 1000, 281 / 1000]`.** -/
theorem boxC05_ok : boxC05.Ok :=
  runsC05.boxOk (C := scC05) (X := boxC05) rfl (39083 / 100000) (62517 / 100000) (1 / 100000000) (by norm_num [boxC05]) (by norm_num [boxC05]) rfl (by norm_num [boxC05])
    (by norm_num [boxC05, tabC05, scC05, SS]) (by norm_num [boxC05, tabC05, scC05, SS])
    (fun b h1 h2 => half_all b h1 (by norm_num [boxC05] at h2; linarith))
    (by norm_num [boxC05]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [boxC05]) (by norm_num) (by norm_num [boxC05])
    (fun _ _ => ⟨1, one_pos, fun _ _ _ => tripleOK_neg (by norm_num [boxC05])⟩)
    (by norm_num) (fun p _ h => target_lt (by norm_num [boxC05]) p h)
    (by norm_num [boxC05, tabC05, scC05, SS]) (by norm_num [boxC05, tabC05, scC05, SS]) (Or.inl rfl) topC05 searchC05

end KSums
