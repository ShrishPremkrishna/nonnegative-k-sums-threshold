import KSums.DataS01

/-! # Kernel checks of table S01: rows from 40, 19 of them -/

namespace KSums

theorem rowsS013 : tabS01.rows 40 19 = true := by decide +kernel

end KSums
