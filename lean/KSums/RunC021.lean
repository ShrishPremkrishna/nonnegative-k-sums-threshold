import KSums.DataC02

/-! # Kernel checks of table C02: rows from 0, 20 of them -/

namespace KSums

theorem rowsC021 : tabC02.rows 0 20 = true := by decide +kernel

end KSums
