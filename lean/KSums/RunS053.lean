import KSums.DataS05

/-! # Kernel checks of table S05: rows from 40, 19 of them -/

namespace KSums

theorem rowsS053 : tabS05.rows 40 19 = true := by decide +kernel

end KSums
