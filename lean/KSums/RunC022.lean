import KSums.DataC02

/-! # Kernel checks of table C02: rows from 20, 20 of them -/

namespace KSums

theorem rowsC022 : tabC02.rows 20 20 = true := by decide +kernel

end KSums
