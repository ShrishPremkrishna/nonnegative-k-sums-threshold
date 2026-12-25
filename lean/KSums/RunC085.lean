import KSums.DataC08

/-! # Kernel checks of table C08: rows from 80, 20 of them -/

namespace KSums

theorem rowsC085 : tabC08.rows 80 20 = true := by decide +kernel

end KSums
