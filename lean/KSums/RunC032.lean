import KSums.DataC03

/-! # Kernel checks of table C03: rows from 20, 20 of them -/

namespace KSums

theorem rowsC032 : tabC03.rows 20 20 = true := by decide +kernel

end KSums
