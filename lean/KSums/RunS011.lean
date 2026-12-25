import KSums.DataS01

/-! # Kernel checks of table S01: rows from 0, 20 of them -/

namespace KSums

theorem rowsS011 : tabS01.rows 0 20 = true := by decide +kernel

end KSums
