import KSums.DataC03

/-! # Kernel checks of table C03: rows from 0, 20 of them -/

namespace KSums

theorem rowsC031 : tabC03.rows 0 20 = true := by decide +kernel

end KSums
