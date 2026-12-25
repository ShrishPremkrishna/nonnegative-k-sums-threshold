import KSums.DataC05

/-! # Kernel checks of table C05: rows from 60, 20 of them -/

namespace KSums

theorem rowsC054 : tabC05.rows 60 20 = true := by decide +kernel

end KSums
