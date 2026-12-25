import KSums.DataC18

/-! # Kernel checks of table C18: rows from 72, 12 of them -/

namespace KSums

theorem rowsC187 : tabC18.rows 72 12 = true := by decide +kernel

end KSums
