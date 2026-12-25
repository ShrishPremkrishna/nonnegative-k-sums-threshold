import KSums.DataC02

/-! # Kernel checks of table C02: rows from 100, 17 of them -/

namespace KSums

theorem rowsC026 : tabC02.rows 100 17 = true := by decide +kernel

end KSums
