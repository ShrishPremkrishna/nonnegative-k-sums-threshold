import KSums.DataC15

/-! # Kernel checks of table C15: rows from 96, 12 of them -/

namespace KSums

theorem rowsC159 : tabC15.rows 96 12 = true := by decide +kernel

end KSums
