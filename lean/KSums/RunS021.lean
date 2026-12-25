import KSums.DataS02

/-! # Kernel checks of table S02: rows from 0, 20 of them -/

namespace KSums

theorem rowsS021 : tabS02.rows 0 20 = true := by decide +kernel

end KSums
