import KSums.DataC03

/-! # Kernel checks of table C03: rows from 40, 20 of them -/

namespace KSums

theorem rowsC033 : tabC03.rows 40 20 = true := by decide +kernel

end KSums
