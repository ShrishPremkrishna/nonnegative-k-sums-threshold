import KSums.DataC20

/-! # Kernel checks of table C20: rows from 72, 12 of them -/

namespace KSums

theorem rowsC207 : tabC20.rows 72 12 = true := by decide +kernel

end KSums
