import KSums.DataC06

/-! # Kernel checks of table C06: rows from 0, 20 of them -/

namespace KSums

theorem rowsC061 : tabC06.rows 0 20 = true := by decide +kernel

end KSums
