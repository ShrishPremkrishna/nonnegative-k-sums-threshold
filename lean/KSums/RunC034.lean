import KSums.DataC03

/-! # Kernel checks of table C03: rows from 60, 20 of them -/

namespace KSums

theorem rowsC034 : tabC03.rows 60 20 = true := by decide +kernel

end KSums
