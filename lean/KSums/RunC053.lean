import KSums.DataC05

/-! # Kernel checks of table C05: rows from 40, 20 of them -/

namespace KSums

theorem rowsC053 : tabC05.rows 40 20 = true := by decide +kernel

end KSums
