import KSums.TieSound
import KSums.TreeC211
import KSums.TreeC212
import KSums.TreeC213

/-! # The search tree of box C21, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC21 : nth scC21.h 0 = 0 := by decide +kernel

theorem topC21 : scC21.top 36 92 = true := by decide +kernel

theorem pC210 : scC21.TieOK qC210 := Prob.run_ok hC21 (by simp) rC210
theorem pC211 : scC21.TieOK qC211 := Prob.run_ok hC21 (by simp [pC210]) rC211
theorem pC212 : scC21.TieOK qC212 := Prob.run_ok hC21 (by simp) rC212
theorem pC213 : scC21.TieOK qC213 := Prob.run_ok hC21 (by simp) rC213
theorem pC214 : scC21.TieOK qC214 := Prob.run_ok hC21 (by simp) rC214
theorem pC215 : scC21.TieOK qC215 := Prob.run_ok hC21 (by simp [pC214]) rC215
theorem pC216 : scC21.TieOK qC216 := Prob.run_ok hC21 (by simp) rC216
theorem pC217 : scC21.TieOK qC217 := Prob.run_ok hC21 (by simp) rC217
theorem pC218 : scC21.TieOK qC218 := Prob.run_ok hC21 (by simp) rC218
theorem pC219 : scC21.TieOK qC219 := Prob.run_ok hC21 (by simp) rC219
theorem pC2110 : scC21.TieOK qC2110 := Prob.run_ok hC21 (by simp) rC2110
theorem pC2111 : scC21.TieOK qC2111 := Prob.run_ok hC21 (by simp) rC2111
theorem pC2112 : scC21.TieOK qC2112 := Prob.run_ok hC21 (by simp [pC2110, pC2111]) rC2112
theorem pC2113 : scC21.TieOK qC2113 := Prob.run_ok hC21 (by simp) rC2113
theorem pC2114 : scC21.TieOK qC2114 := Prob.run_ok hC21 (by simp) rC2114
theorem pC2115 : scC21.TieOK qC2115 := Prob.run_ok hC21 (by simp) rC2115
theorem pC2116 : scC21.TieOK qC2116 := Prob.run_ok hC21 (by simp) rC2116
theorem pC2117 : scC21.TieOK qC2117 := Prob.run_ok hC21 (by simp) rC2117
theorem pC2118 : scC21.TieOK qC2118 := Prob.run_ok hC21 (by simp) rC2118
theorem pC2119 : scC21.TieOK qC2119 := Prob.run_ok hC21 (by simp) rC2119
theorem pC2120 : scC21.TieOK qC2120 := Prob.run_ok hC21 (by simp) rC2120
theorem pC2121 : scC21.TieOK qC2121 := Prob.run_ok hC21 (by simp) rC2121
theorem pC2122 : scC21.TieOK qC2122 := Prob.run_ok hC21 (by simp) rC2122
theorem pC2123 : scC21.TieOK qC2123 := Prob.run_ok hC21 (by simp [pC2121, pC2122]) rC2123
theorem pC2124 : scC21.TieOK qC2124 := Prob.run_ok hC21 (by simp) rC2124
theorem pC2125 : scC21.TieOK qC2125 := Prob.run_ok hC21 (by simp) rC2125
theorem pC2126 : scC21.TieOK qC2126 := Prob.run_ok hC21 (by simp) rC2126
theorem pC2127 : scC21.TieOK qC2127 := Prob.run_ok hC21 (by simp) rC2127
theorem pC2128 : scC21.TieOK qC2128 := Prob.run_ok hC21 (by simp) rC2128
theorem pC2129 : scC21.TieOK qC2129 := Prob.run_ok hC21 (by simp) rC2129
theorem pC2130 : scC21.TieOK qC2130 := Prob.run_ok hC21 (by simp) rC2130
theorem pC2131 : scC21.TieOK qC2131 := Prob.run_ok hC21 (by simp) rC2131
theorem pC2132 : scC21.TieOK qC2132 := Prob.run_ok hC21 (by simp) rC2132
theorem pC2133 : scC21.TieOK qC2133 := Prob.run_ok hC21 (by simp) rC2133
theorem pC2134 : scC21.TieOK qC2134 := Prob.run_ok hC21 (by simp) rC2134
theorem pC2135 : scC21.TieOK qC2135 := Prob.run_ok hC21 (by simp) rC2135
theorem pC2136 : scC21.TieOK qC2136 := Prob.run_ok hC21 (by simp) rC2136
theorem pC2137 : scC21.TieOK qC2137 := Prob.run_ok hC21 (by simp) rC2137
theorem pC2138 : scC21.TieOK qC2138 := Prob.run_ok hC21 (by simp) rC2138
theorem pC2139 : scC21.TieOK qC2139 := Prob.run_ok hC21 (by simp) rC2139
theorem pC2140 : scC21.TieOK qC2140 := Prob.run_ok hC21 (by simp) rC2140
theorem pC2141 : scC21.TieOK qC2141 := Prob.run_ok hC21 (by simp) rC2141
theorem pC2142 : scC21.TieOK qC2142 := Prob.run_ok hC21 (by simp) rC2142
theorem pC2143 : scC21.TieOK qC2143 := Prob.run_ok hC21 (by simp) rC2143
theorem pC2144 : scC21.TieOK qC2144 := Prob.run_ok hC21 (by simp) rC2144
theorem pC2145 : scC21.TieOK qC2145 := Prob.run_ok hC21 (by simp) rC2145
theorem pC2146 : scC21.TieOK qC2146 := Prob.run_ok hC21 (by simp) rC2146
theorem pC2147 : scC21.TieOK qC2147 := Prob.run_ok hC21 (by simp) rC2147
theorem pC2148 : scC21.TieOK qC2148 := Prob.run_ok hC21 (by simp) rC2148
theorem pC2149 : scC21.TieOK qC2149 := Prob.run_ok hC21 (by simp) rC2149
theorem pC2150 : scC21.TieOK qC2150 := Prob.run_ok hC21 (by simp) rC2150
theorem pC2151 : scC21.TieOK qC2151 := Prob.run_ok hC21 (by simp) rC2151
theorem pC2152 : scC21.TieOK qC2152 := Prob.run_ok hC21 (by simp) rC2152
theorem pC2153 : scC21.TieOK qC2153 := Prob.run_ok hC21 (by simp) rC2153
theorem pC2154 : scC21.TieOK qC2154 := Prob.run_ok hC21 (by simp) rC2154
theorem pC2155 : scC21.TieOK qC2155 := Prob.run_ok hC21 (by simp) rC2155
theorem pC2156 : scC21.TieOK qC2156 := Prob.run_ok hC21 (by simp [pC2154, pC2155]) rC2156
theorem pC2157 : scC21.TieOK qC2157 := Prob.run_ok hC21 (by simp) rC2157
theorem kC210 : scC21.Cl nC210 := SC.runT_ok hC21 (by simp) (by simp) cC210
theorem kC211 : scC21.Cl nC211 := SC.runT_ok hC21 (by simp [kC210]) (by simp [pC211, pC212]) cC211
theorem kC212 : scC21.Cl nC212 := SC.runT_ok hC21 (by simp) (by simp [pC213, pC215, pC216, pC217, pC218, pC219, pC2112, pC2113, pC2114, pC2115, pC2116, pC2117, pC2118, pC2119, pC2120, pC2123]) cC212
theorem kC213 : scC21.Cl (root true 36) := SC.runT_ok hC21 (by simp [kC211, kC212]) (by simp [pC2119, pC2124, pC2125, pC2126, pC2127, pC2128, pC2129, pC2130, pC2131, pC2132, pC2133, pC2134, pC2135, pC2136, pC2137, pC2138, pC2139, pC2140, pC2141, pC2142, pC2143, pC2144, pC2145, pC2146, pC2147, pC2148, pC2149]) cC213
theorem kC214 : scC21.Cl nC214 := SC.runT_ok hC21 (by simp) (by simp [pC2150, pC2151, pC2152, pC2153, pC2156, pC2157]) cC214
theorem kC215 : scC21.Cl (root false 36) := SC.runT_ok hC21 (by simp [kC214]) (by simp) cC215

/-- The two first nodes of box C21. -/
theorem searchC21 : scC21.Cl (root true 36) ∧ scC21.Cl (root false 36) := ⟨kC213, kC215⟩

end KSums
