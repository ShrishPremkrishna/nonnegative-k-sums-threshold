import KSums.DataC05

/-! # Kernel checks of table C05: rows from 80, 20 of them -/

namespace KSums

theorem rowsC055 : tabC05.rows 80 20 = true := by decide +kernel

end KSums
