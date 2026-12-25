import KSums.DataC18

/-! # Kernel checks of table C18: rows from 36, 12 of them -/

namespace KSums

theorem rowsC184 : tabC18.rows 36 12 = true := by decide +kernel

end KSums
