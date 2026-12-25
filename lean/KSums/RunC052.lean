import KSums.DataC05

/-! # Kernel checks of table C05: rows from 20, 20 of them -/

namespace KSums

theorem rowsC052 : tabC05.rows 20 20 = true := by decide +kernel

end KSums
