import KSums.DataC20

/-! # Kernel checks of table C20: rows from 12, 12 of them -/

namespace KSums

theorem rowsC202 : tabC20.rows 12 12 = true := by decide +kernel

end KSums
