import KSums.DataC20

/-! # Kernel checks of table C20: rows from 84, 12 of them -/

namespace KSums

theorem rowsC208 : tabC20.rows 84 12 = true := by decide +kernel

end KSums
