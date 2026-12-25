import KSums.DataC18

/-! # Kernel checks of table C18: rows from 48, 12 of them -/

namespace KSums

theorem rowsC185 : tabC18.rows 48 12 = true := by decide +kernel

end KSums
