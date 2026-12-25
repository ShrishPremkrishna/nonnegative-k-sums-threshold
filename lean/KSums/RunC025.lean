import KSums.DataC02

/-! # Kernel checks of table C02: rows from 80, 20 of them -/

namespace KSums

theorem rowsC025 : tabC02.rows 80 20 = true := by decide +kernel

end KSums
