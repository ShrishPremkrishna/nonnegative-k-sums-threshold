import KSums.DataS07

/-! # Kernel checks of table S07: rows from 20, 20 of them -/

namespace KSums

theorem rowsS072 : tabS07.rows 20 20 = true := by decide +kernel

end KSums
