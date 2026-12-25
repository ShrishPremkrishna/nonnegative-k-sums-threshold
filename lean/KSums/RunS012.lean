import KSums.DataS01

/-! # Kernel checks of table S01: rows from 20, 20 of them -/

namespace KSums

theorem rowsS012 : tabS01.rows 20 20 = true := by decide +kernel

end KSums
