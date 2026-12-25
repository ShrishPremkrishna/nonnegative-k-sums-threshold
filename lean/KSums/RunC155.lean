import KSums.DataC15

/-! # Kernel checks of table C15: rows from 48, 12 of them -/

namespace KSums

theorem rowsC155 : tabC15.rows 48 12 = true := by decide +kernel

end KSums
