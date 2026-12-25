import KSums.DataC02

/-! # Kernel checks of table C02: rows from 60, 20 of them -/

namespace KSums

theorem rowsC024 : tabC02.rows 60 20 = true := by decide +kernel

end KSums
