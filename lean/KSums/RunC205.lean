import KSums.DataC20

/-! # Kernel checks of table C20: rows from 48, 12 of them -/

namespace KSums

theorem rowsC205 : tabC20.rows 48 12 = true := by decide +kernel

end KSums
