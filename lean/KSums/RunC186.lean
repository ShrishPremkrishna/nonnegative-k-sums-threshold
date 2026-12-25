import KSums.DataC18

/-! # Kernel checks of table C18: rows from 60, 12 of them -/

namespace KSums

theorem rowsC186 : tabC18.rows 60 12 = true := by decide +kernel

end KSums
