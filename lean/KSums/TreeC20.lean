import KSums.TieSound
import KSums.TreeC201
import KSums.TreeC202
import KSums.TreeC203

/-! # The search tree of box C20, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC20 : nth scC20.h 0 = 0 := by decide +kernel

theorem topC20 : scC20.top 36 92 = true := by decide +kernel

theorem pC200 : scC20.TieOK qC200 := Prob.run_ok hC20 (by simp) rC200
theorem pC201 : scC20.TieOK qC201 := Prob.run_ok hC20 (by simp [pC200]) rC201
theorem pC202 : scC20.TieOK qC202 := Prob.run_ok hC20 (by simp) rC202
theorem pC203 : scC20.TieOK qC203 := Prob.run_ok hC20 (by simp) rC203
theorem pC204 : scC20.TieOK qC204 := Prob.run_ok hC20 (by simp) rC204
theorem pC205 : scC20.TieOK qC205 := Prob.run_ok hC20 (by simp [pC204]) rC205
theorem pC206 : scC20.TieOK qC206 := Prob.run_ok hC20 (by simp) rC206
theorem pC207 : scC20.TieOK qC207 := Prob.run_ok hC20 (by simp) rC207
theorem pC208 : scC20.TieOK qC208 := Prob.run_ok hC20 (by simp) rC208
theorem pC209 : scC20.TieOK qC209 := Prob.run_ok hC20 (by simp) rC209
theorem pC2010 : scC20.TieOK qC2010 := Prob.run_ok hC20 (by simp) rC2010
theorem pC2011 : scC20.TieOK qC2011 := Prob.run_ok hC20 (by simp [pC2010]) rC2011
theorem pC2012 : scC20.TieOK qC2012 := Prob.run_ok hC20 (by simp) rC2012
theorem pC2013 : scC20.TieOK qC2013 := Prob.run_ok hC20 (by simp [pC2012]) rC2013
theorem pC2014 : scC20.TieOK qC2014 := Prob.run_ok hC20 (by simp) rC2014
theorem pC2015 : scC20.TieOK qC2015 := Prob.run_ok hC20 (by simp) rC2015
theorem pC2016 : scC20.TieOK qC2016 := Prob.run_ok hC20 (by simp [pC2014, pC2015]) rC2016
theorem pC2017 : scC20.TieOK qC2017 := Prob.run_ok hC20 (by simp) rC2017
theorem pC2018 : scC20.TieOK qC2018 := Prob.run_ok hC20 (by simp) rC2018
theorem pC2019 : scC20.TieOK qC2019 := Prob.run_ok hC20 (by simp [pC2017, pC2018]) rC2019
theorem pC2020 : scC20.TieOK qC2020 := Prob.run_ok hC20 (by simp) rC2020
theorem pC2021 : scC20.TieOK qC2021 := Prob.run_ok hC20 (by simp) rC2021
theorem pC2022 : scC20.TieOK qC2022 := Prob.run_ok hC20 (by simp) rC2022
theorem pC2023 : scC20.TieOK qC2023 := Prob.run_ok hC20 (by simp) rC2023
theorem pC2024 : scC20.TieOK qC2024 := Prob.run_ok hC20 (by simp) rC2024
theorem pC2025 : scC20.TieOK qC2025 := Prob.run_ok hC20 (by simp) rC2025
theorem pC2026 : scC20.TieOK qC2026 := Prob.run_ok hC20 (by simp) rC2026
theorem pC2027 : scC20.TieOK qC2027 := Prob.run_ok hC20 (by simp) rC2027
theorem pC2028 : scC20.TieOK qC2028 := Prob.run_ok hC20 (by simp) rC2028
theorem pC2029 : scC20.TieOK qC2029 := Prob.run_ok hC20 (by simp) rC2029
theorem pC2030 : scC20.TieOK qC2030 := Prob.run_ok hC20 (by simp) rC2030
theorem pC2031 : scC20.TieOK qC2031 := Prob.run_ok hC20 (by simp) rC2031
theorem pC2032 : scC20.TieOK qC2032 := Prob.run_ok hC20 (by simp) rC2032
theorem pC2033 : scC20.TieOK qC2033 := Prob.run_ok hC20 (by simp) rC2033
theorem pC2034 : scC20.TieOK qC2034 := Prob.run_ok hC20 (by simp) rC2034
theorem pC2035 : scC20.TieOK qC2035 := Prob.run_ok hC20 (by simp) rC2035
theorem pC2036 : scC20.TieOK qC2036 := Prob.run_ok hC20 (by simp) rC2036
theorem pC2037 : scC20.TieOK qC2037 := Prob.run_ok hC20 (by simp) rC2037
theorem pC2038 : scC20.TieOK qC2038 := Prob.run_ok hC20 (by simp) rC2038
theorem pC2039 : scC20.TieOK qC2039 := Prob.run_ok hC20 (by simp [pC2038]) rC2039
theorem pC2040 : scC20.TieOK qC2040 := Prob.run_ok hC20 (by simp) rC2040
theorem pC2041 : scC20.TieOK qC2041 := Prob.run_ok hC20 (by simp) rC2041
theorem pC2042 : scC20.TieOK qC2042 := Prob.run_ok hC20 (by simp) rC2042
theorem pC2043 : scC20.TieOK qC2043 := Prob.run_ok hC20 (by simp) rC2043
theorem pC2044 : scC20.TieOK qC2044 := Prob.run_ok hC20 (by simp) rC2044
theorem pC2045 : scC20.TieOK qC2045 := Prob.run_ok hC20 (by simp) rC2045
theorem pC2046 : scC20.TieOK qC2046 := Prob.run_ok hC20 (by simp [pC2044, pC2045]) rC2046
theorem pC2047 : scC20.TieOK qC2047 := Prob.run_ok hC20 (by simp) rC2047
theorem kC200 : scC20.Cl nC200 := SC.runT_ok hC20 (by simp) (by simp) cC200
theorem kC201 : scC20.Cl nC201 := SC.runT_ok hC20 (by simp [kC200]) (by simp) cC201
theorem kC202 : scC20.Cl nC202 := SC.runT_ok hC20 (by simp) (by simp) cC202
theorem kC203 : scC20.Cl nC203 := SC.runT_ok hC20 (by simp) (by simp) cC203
theorem kC204 : scC20.Cl nC204 := SC.runT_ok hC20 (by simp [kC202, kC203]) (by simp) cC204
theorem kC205 : scC20.Cl nC205 := SC.runT_ok hC20 (by simp) (by simp [pC203, pC205, pC206, pC207, pC208, pC209, pC2011, pC2013, pC2016, pC2019]) cC205
theorem kC206 : scC20.Cl nC206 := SC.runT_ok hC20 (by simp) (by simp) cC206
theorem kC207 : scC20.Cl nC207 := SC.runT_ok hC20 (by simp [kC201, kC204, kC205, kC206]) (by simp [pC201, pC202, pC2020, pC2021, pC2022, pC2023, pC2024, pC2025, pC2026, pC2027, pC2028, pC2029, pC2030, pC2031, pC2032, pC2033, pC2034, pC2035, pC2036, pC2037, pC2039]) cC207
theorem kC208 : scC20.Cl (root true 36) := SC.runT_ok hC20 (by simp [kC207]) (by simp) cC208
theorem kC209 : scC20.Cl nC209 := SC.runT_ok hC20 (by simp) (by simp [pC2040, pC2041, pC2042, pC2043, pC2046]) cC209
theorem kC2010 : scC20.Cl nC2010 := SC.runT_ok hC20 (by simp [kC209]) (by simp [pC2047]) cC2010
theorem kC2011 : scC20.Cl (root false 36) := SC.runT_ok hC20 (by simp [kC2010]) (by simp) cC2011

/-- The two first nodes of box C20. -/
theorem searchC20 : scC20.Cl (root true 36) ∧ scC20.Cl (root false 36) := ⟨kC208, kC2011⟩

end KSums
