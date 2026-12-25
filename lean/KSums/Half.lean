import KSums.BoxS01
import KSums.BoxS02
import KSums.BoxS03
import KSums.BoxS04
import KSums.BoxS05
import KSums.BoxS06

/-! # The source bound on the whole range of transformed biases, written by `kernel2/mkbox.py half` -/

namespace KSums

theorem half_all (b : ℝ) (h1 : 1 / 3 ≤ b) (h2 : b ≤ 2353 / 5000) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  rcases le_total b (7 / 20) with h | h
  · exact sourceS01 b (by linarith) h l
  rcases le_total b (37 / 100) with h | h
  · exact sourceS02 b (by linarith) h l
  rcases le_total b (39 / 100) with h | h
  · exact sourceS03 b (by linarith) h l
  rcases le_total b (41 / 100) with h | h
  · exact sourceS04 b (by linarith) h l
  rcases le_total b (11 / 25) with h | h
  · exact sourceS05 b (by linarith) h l
  exact sourceS06 b h h2 l

end KSums
