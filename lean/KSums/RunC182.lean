import KSums.DataC18

/-! # Kernel checks of table C18: rows from 12, 12 of them -/

namespace KSums

theorem rowsC182 : tabC18.rows 12 12 = true := by decide +kernel

end KSums
