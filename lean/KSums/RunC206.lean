import KSums.DataC20

/-! # Kernel checks of table C20: rows from 60, 12 of them -/

namespace KSums

theorem rowsC206 : tabC20.rows 60 12 = true := by decide +kernel

end KSums
