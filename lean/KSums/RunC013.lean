import KSums.DataC01

/-! # Kernel checks of table C01: rows from 40, 20 of them -/

namespace KSums

theorem rowsC013 : tabC01.rows 40 20 = true := by decide +kernel

end KSums
