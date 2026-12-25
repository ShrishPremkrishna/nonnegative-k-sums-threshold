import KSums.DataC18

/-! # Kernel checks of table C18: rows from 108, 9 of them -/

namespace KSums

theorem rowsC1810 : tabC18.rows 108 9 = true := by decide +kernel

end KSums
