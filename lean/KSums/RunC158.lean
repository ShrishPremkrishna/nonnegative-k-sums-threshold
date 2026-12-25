import KSums.DataC15

/-! # Kernel checks of table C15: rows from 84, 12 of them -/

namespace KSums

theorem rowsC158 : tabC15.rows 84 12 = true := by decide +kernel

end KSums
