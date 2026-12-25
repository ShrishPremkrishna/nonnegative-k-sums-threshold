import KSums.DataC06

/-! # Kernel checks of table C06: rows from 80, 20 of them -/

namespace KSums

theorem rowsC065 : tabC06.rows 80 20 = true := by decide +kernel

end KSums
