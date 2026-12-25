import KSums.DataC18

/-! # Kernel checks of table C18: rows from 96, 12 of them -/

namespace KSums

theorem rowsC189 : tabC18.rows 96 12 = true := by decide +kernel

end KSums
