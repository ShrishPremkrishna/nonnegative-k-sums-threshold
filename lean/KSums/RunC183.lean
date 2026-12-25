import KSums.DataC18

/-! # Kernel checks of table C18: rows from 24, 12 of them -/

namespace KSums

theorem rowsC183 : tabC18.rows 24 12 = true := by decide +kernel

end KSums
