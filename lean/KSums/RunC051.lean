import KSums.DataC05

/-! # Kernel checks of table C05: rows from 0, 20 of them -/

namespace KSums

theorem rowsC051 : tabC05.rows 0 20 = true := by decide +kernel

end KSums
