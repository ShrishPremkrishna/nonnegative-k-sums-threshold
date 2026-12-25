import KSums.DataC04

/-! # Kernel checks of table C04: rows from 0, 20 of them -/

namespace KSums

theorem rowsC041 : tabC04.rows 0 20 = true := by decide +kernel

end KSums
