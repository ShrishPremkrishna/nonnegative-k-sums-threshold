import KSums.DataC20

/-! # Kernel checks of table C20: rows from 36, 12 of them -/

namespace KSums

theorem rowsC204 : tabC20.rows 36 12 = true := by decide +kernel

end KSums
