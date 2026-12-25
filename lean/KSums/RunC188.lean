import KSums.DataC18

/-! # Kernel checks of table C18: rows from 84, 12 of them -/

namespace KSums

theorem rowsC188 : tabC18.rows 84 12 = true := by decide +kernel

end KSums
