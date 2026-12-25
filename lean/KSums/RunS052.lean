import KSums.DataS05

/-! # Kernel checks of table S05: rows from 20, 20 of them -/

namespace KSums

theorem rowsS052 : tabS05.rows 20 20 = true := by decide +kernel

end KSums
