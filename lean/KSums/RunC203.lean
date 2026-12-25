import KSums.DataC20

/-! # Kernel checks of table C20: rows from 24, 12 of them -/

namespace KSums

theorem rowsC203 : tabC20.rows 24 12 = true := by decide +kernel

end KSums
