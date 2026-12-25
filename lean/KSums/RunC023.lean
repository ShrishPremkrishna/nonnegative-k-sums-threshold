import KSums.DataC02

/-! # Kernel checks of table C02: rows from 40, 20 of them -/

namespace KSums

theorem rowsC023 : tabC02.rows 40 20 = true := by decide +kernel

end KSums
