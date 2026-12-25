import KSums.DataS05

/-! # Kernel checks of table S05: rows from 0, 20 of them -/

namespace KSums

theorem rowsS051 : tabS05.rows 0 20 = true := by decide +kernel

end KSums
