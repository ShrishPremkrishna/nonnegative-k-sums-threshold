import KSums.DataC20

/-! # Kernel checks of table C20: rows from 96, 12 of them -/

namespace KSums

theorem rowsC209 : tabC20.rows 96 12 = true := by decide +kernel

end KSums
