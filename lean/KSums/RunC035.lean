import KSums.DataC03

/-! # Kernel checks of table C03: rows from 80, 20 of them -/

namespace KSums

theorem rowsC035 : tabC03.rows 80 20 = true := by decide +kernel

end KSums
