import KSums.DataC03

/-! # Kernel checks of table C03: rows from 100, 17 of them -/

namespace KSums

theorem rowsC036 : tabC03.rows 100 17 = true := by decide +kernel

end KSums
