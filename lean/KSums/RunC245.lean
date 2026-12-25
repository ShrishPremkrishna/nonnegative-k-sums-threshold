import KSums.DataC24

/-! # Kernel checks of table C24: rows from 48, 12 of them -/

namespace KSums

theorem rowsC245 : tabC24.rows 48 12 = true := by decide +kernel

end KSums
