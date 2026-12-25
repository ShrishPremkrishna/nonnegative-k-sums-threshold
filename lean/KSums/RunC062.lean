import KSums.DataC06

/-! # Kernel checks of table C06: rows from 20, 20 of them -/

namespace KSums

theorem rowsC062 : tabC06.rows 20 20 = true := by decide +kernel

end KSums
