import KSums.TieSound
import KSums.TreeC221
import KSums.TreeC222
import KSums.TreeC223

/-! # The search tree of box C22, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC22 : nth scC22.h 0 = 0 := by decide +kernel

theorem topC22 : scC22.top 36 92 = true := by decide +kernel

theorem pC220 : scC22.TieOK qC220 := Prob.run_ok hC22 (by simp) rC220
theorem pC221 : scC22.TieOK qC221 := Prob.run_ok hC22 (by simp [pC220]) rC221
theorem pC222 : scC22.TieOK qC222 := Prob.run_ok hC22 (by simp) rC222
theorem pC223 : scC22.TieOK qC223 := Prob.run_ok hC22 (by simp) rC223
theorem pC224 : scC22.TieOK qC224 := Prob.run_ok hC22 (by simp) rC224
theorem pC225 : scC22.TieOK qC225 := Prob.run_ok hC22 (by simp [pC224]) rC225
theorem pC226 : scC22.TieOK qC226 := Prob.run_ok hC22 (by simp) rC226
theorem pC227 : scC22.TieOK qC227 := Prob.run_ok hC22 (by simp) rC227
theorem pC228 : scC22.TieOK qC228 := Prob.run_ok hC22 (by simp) rC228
theorem pC229 : scC22.TieOK qC229 := Prob.run_ok hC22 (by simp) rC229
theorem pC2210 : scC22.TieOK qC2210 := Prob.run_ok hC22 (by simp) rC2210
theorem pC2211 : scC22.TieOK qC2211 := Prob.run_ok hC22 (by simp) rC2211
theorem pC2212 : scC22.TieOK qC2212 := Prob.run_ok hC22 (by simp) rC2212
theorem pC2213 : scC22.TieOK qC2213 := Prob.run_ok hC22 (by simp) rC2213
theorem pC2214 : scC22.TieOK qC2214 := Prob.run_ok hC22 (by simp) rC2214
theorem pC2215 : scC22.TieOK qC2215 := Prob.run_ok hC22 (by simp) rC2215
theorem pC2216 : scC22.TieOK qC2216 := Prob.run_ok hC22 (by simp) rC2216
theorem pC2217 : scC22.TieOK qC2217 := Prob.run_ok hC22 (by simp) rC2217
theorem pC2218 : scC22.TieOK qC2218 := Prob.run_ok hC22 (by simp) rC2218
theorem pC2219 : scC22.TieOK qC2219 := Prob.run_ok hC22 (by simp) rC2219
theorem pC2220 : scC22.TieOK qC2220 := Prob.run_ok hC22 (by simp) rC2220
theorem pC2221 : scC22.TieOK qC2221 := Prob.run_ok hC22 (by simp) rC2221
theorem pC2222 : scC22.TieOK qC2222 := Prob.run_ok hC22 (by simp) rC2222
theorem pC2223 : scC22.TieOK qC2223 := Prob.run_ok hC22 (by simp) rC2223
theorem pC2224 : scC22.TieOK qC2224 := Prob.run_ok hC22 (by simp) rC2224
theorem pC2225 : scC22.TieOK qC2225 := Prob.run_ok hC22 (by simp) rC2225
theorem pC2226 : scC22.TieOK qC2226 := Prob.run_ok hC22 (by simp) rC2226
theorem pC2227 : scC22.TieOK qC2227 := Prob.run_ok hC22 (by simp) rC2227
theorem pC2228 : scC22.TieOK qC2228 := Prob.run_ok hC22 (by simp) rC2228
theorem pC2229 : scC22.TieOK qC2229 := Prob.run_ok hC22 (by simp) rC2229
theorem pC2230 : scC22.TieOK qC2230 := Prob.run_ok hC22 (by simp) rC2230
theorem pC2231 : scC22.TieOK qC2231 := Prob.run_ok hC22 (by simp) rC2231
theorem pC2232 : scC22.TieOK qC2232 := Prob.run_ok hC22 (by simp) rC2232
theorem pC2233 : scC22.TieOK qC2233 := Prob.run_ok hC22 (by simp) rC2233
theorem pC2234 : scC22.TieOK qC2234 := Prob.run_ok hC22 (by simp) rC2234
theorem pC2235 : scC22.TieOK qC2235 := Prob.run_ok hC22 (by simp) rC2235
theorem pC2236 : scC22.TieOK qC2236 := Prob.run_ok hC22 (by simp) rC2236
theorem pC2237 : scC22.TieOK qC2237 := Prob.run_ok hC22 (by simp) rC2237
theorem pC2238 : scC22.TieOK qC2238 := Prob.run_ok hC22 (by simp) rC2238
theorem pC2239 : scC22.TieOK qC2239 := Prob.run_ok hC22 (by simp) rC2239
theorem pC2240 : scC22.TieOK qC2240 := Prob.run_ok hC22 (by simp) rC2240
theorem pC2241 : scC22.TieOK qC2241 := Prob.run_ok hC22 (by simp) rC2241
theorem pC2242 : scC22.TieOK qC2242 := Prob.run_ok hC22 (by simp) rC2242
theorem pC2243 : scC22.TieOK qC2243 := Prob.run_ok hC22 (by simp) rC2243
theorem pC2244 : scC22.TieOK qC2244 := Prob.run_ok hC22 (by simp) rC2244
theorem pC2245 : scC22.TieOK qC2245 := Prob.run_ok hC22 (by simp) rC2245
theorem pC2246 : scC22.TieOK qC2246 := Prob.run_ok hC22 (by simp) rC2246
theorem pC2247 : scC22.TieOK qC2247 := Prob.run_ok hC22 (by simp) rC2247
theorem pC2248 : scC22.TieOK qC2248 := Prob.run_ok hC22 (by simp) rC2248
theorem pC2249 : scC22.TieOK qC2249 := Prob.run_ok hC22 (by simp) rC2249
theorem pC2250 : scC22.TieOK qC2250 := Prob.run_ok hC22 (by simp) rC2250
theorem pC2251 : scC22.TieOK qC2251 := Prob.run_ok hC22 (by simp) rC2251
theorem pC2252 : scC22.TieOK qC2252 := Prob.run_ok hC22 (by simp) rC2252
theorem pC2253 : scC22.TieOK qC2253 := Prob.run_ok hC22 (by simp) rC2253
theorem pC2254 : scC22.TieOK qC2254 := Prob.run_ok hC22 (by simp) rC2254
theorem pC2255 : scC22.TieOK qC2255 := Prob.run_ok hC22 (by simp) rC2255
theorem pC2256 : scC22.TieOK qC2256 := Prob.run_ok hC22 (by simp) rC2256
theorem pC2257 : scC22.TieOK qC2257 := Prob.run_ok hC22 (by simp) rC2257
theorem pC2258 : scC22.TieOK qC2258 := Prob.run_ok hC22 (by simp) rC2258
theorem pC2259 : scC22.TieOK qC2259 := Prob.run_ok hC22 (by simp) rC2259
theorem pC2260 : scC22.TieOK qC2260 := Prob.run_ok hC22 (by simp) rC2260
theorem pC2261 : scC22.TieOK qC2261 := Prob.run_ok hC22 (by simp) rC2261
theorem pC2262 : scC22.TieOK qC2262 := Prob.run_ok hC22 (by simp) rC2262
theorem pC2263 : scC22.TieOK qC2263 := Prob.run_ok hC22 (by simp) rC2263
theorem pC2264 : scC22.TieOK qC2264 := Prob.run_ok hC22 (by simp) rC2264
theorem pC2265 : scC22.TieOK qC2265 := Prob.run_ok hC22 (by simp) rC2265
theorem pC2266 : scC22.TieOK qC2266 := Prob.run_ok hC22 (by simp) rC2266
theorem pC2267 : scC22.TieOK qC2267 := Prob.run_ok hC22 (by simp) rC2267
theorem pC2268 : scC22.TieOK qC2268 := Prob.run_ok hC22 (by simp) rC2268
theorem pC2269 : scC22.TieOK qC2269 := Prob.run_ok hC22 (by simp) rC2269
theorem pC2270 : scC22.TieOK qC2270 := Prob.run_ok hC22 (by simp) rC2270
theorem pC2271 : scC22.TieOK qC2271 := Prob.run_ok hC22 (by simp) rC2271
theorem pC2272 : scC22.TieOK qC2272 := Prob.run_ok hC22 (by simp) rC2272
theorem pC2273 : scC22.TieOK qC2273 := Prob.run_ok hC22 (by simp) rC2273
theorem pC2274 : scC22.TieOK qC2274 := Prob.run_ok hC22 (by simp) rC2274
theorem pC2275 : scC22.TieOK qC2275 := Prob.run_ok hC22 (by simp) rC2275
theorem pC2276 : scC22.TieOK qC2276 := Prob.run_ok hC22 (by simp) rC2276
theorem pC2277 : scC22.TieOK qC2277 := Prob.run_ok hC22 (by simp) rC2277
theorem pC2278 : scC22.TieOK qC2278 := Prob.run_ok hC22 (by simp) rC2278
theorem pC2279 : scC22.TieOK qC2279 := Prob.run_ok hC22 (by simp) rC2279
theorem pC2280 : scC22.TieOK qC2280 := Prob.run_ok hC22 (by simp) rC2280
theorem pC2281 : scC22.TieOK qC2281 := Prob.run_ok hC22 (by simp) rC2281
theorem pC2282 : scC22.TieOK qC2282 := Prob.run_ok hC22 (by simp) rC2282
theorem pC2283 : scC22.TieOK qC2283 := Prob.run_ok hC22 (by simp) rC2283
theorem pC2284 : scC22.TieOK qC2284 := Prob.run_ok hC22 (by simp) rC2284
theorem pC2285 : scC22.TieOK qC2285 := Prob.run_ok hC22 (by simp) rC2285
theorem pC2286 : scC22.TieOK qC2286 := Prob.run_ok hC22 (by simp) rC2286
theorem pC2287 : scC22.TieOK qC2287 := Prob.run_ok hC22 (by simp) rC2287
theorem pC2288 : scC22.TieOK qC2288 := Prob.run_ok hC22 (by simp) rC2288
theorem pC2289 : scC22.TieOK qC2289 := Prob.run_ok hC22 (by simp) rC2289
theorem pC2290 : scC22.TieOK qC2290 := Prob.run_ok hC22 (by simp) rC2290
theorem pC2291 : scC22.TieOK qC2291 := Prob.run_ok hC22 (by simp) rC2291
theorem pC2292 : scC22.TieOK qC2292 := Prob.run_ok hC22 (by simp) rC2292
theorem pC2293 : scC22.TieOK qC2293 := Prob.run_ok hC22 (by simp) rC2293
theorem pC2294 : scC22.TieOK qC2294 := Prob.run_ok hC22 (by simp) rC2294
theorem pC2295 : scC22.TieOK qC2295 := Prob.run_ok hC22 (by simp) rC2295
theorem pC2296 : scC22.TieOK qC2296 := Prob.run_ok hC22 (by simp) rC2296
theorem pC2297 : scC22.TieOK qC2297 := Prob.run_ok hC22 (by simp) rC2297
theorem pC2298 : scC22.TieOK qC2298 := Prob.run_ok hC22 (by simp) rC2298
theorem pC2299 : scC22.TieOK qC2299 := Prob.run_ok hC22 (by simp) rC2299
theorem pC22100 : scC22.TieOK qC22100 := Prob.run_ok hC22 (by simp) rC22100
theorem pC22101 : scC22.TieOK qC22101 := Prob.run_ok hC22 (by simp) rC22101
theorem pC22102 : scC22.TieOK qC22102 := Prob.run_ok hC22 (by simp) rC22102
theorem pC22103 : scC22.TieOK qC22103 := Prob.run_ok hC22 (by simp) rC22103
theorem pC22104 : scC22.TieOK qC22104 := Prob.run_ok hC22 (by simp) rC22104
theorem pC22105 : scC22.TieOK qC22105 := Prob.run_ok hC22 (by simp) rC22105
theorem pC22106 : scC22.TieOK qC22106 := Prob.run_ok hC22 (by simp) rC22106
theorem pC22107 : scC22.TieOK qC22107 := Prob.run_ok hC22 (by simp) rC22107
theorem pC22108 : scC22.TieOK qC22108 := Prob.run_ok hC22 (by simp) rC22108
theorem pC22109 : scC22.TieOK qC22109 := Prob.run_ok hC22 (by simp) rC22109
theorem pC22110 : scC22.TieOK qC22110 := Prob.run_ok hC22 (by simp) rC22110
theorem pC22111 : scC22.TieOK qC22111 := Prob.run_ok hC22 (by simp) rC22111
theorem pC22112 : scC22.TieOK qC22112 := Prob.run_ok hC22 (by simp) rC22112
theorem pC22113 : scC22.TieOK qC22113 := Prob.run_ok hC22 (by simp) rC22113
theorem pC22114 : scC22.TieOK qC22114 := Prob.run_ok hC22 (by simp) rC22114
theorem pC22115 : scC22.TieOK qC22115 := Prob.run_ok hC22 (by simp) rC22115
theorem pC22116 : scC22.TieOK qC22116 := Prob.run_ok hC22 (by simp) rC22116
theorem pC22117 : scC22.TieOK qC22117 := Prob.run_ok hC22 (by simp) rC22117
theorem pC22118 : scC22.TieOK qC22118 := Prob.run_ok hC22 (by simp) rC22118
theorem pC22119 : scC22.TieOK qC22119 := Prob.run_ok hC22 (by simp) rC22119
theorem kC220 : scC22.Cl nC220 := SC.runT_ok hC22 (by simp) (by simp [pC221, pC222]) cC220
theorem kC221 : scC22.Cl nC221 := SC.runT_ok hC22 (by simp [kC220]) (by simp [pC223, pC225, pC226, pC227, pC228, pC229, pC2210, pC2211, pC2212, pC2213, pC2214, pC2215, pC2216, pC2217, pC2218, pC2219, pC2220, pC2221, pC2222, pC2223, pC2224, pC2225, pC2226, pC2227, pC2228, pC2229, pC2230, pC2231, pC2232, pC2233, pC2234, pC2235, pC2236, pC2237, pC2238, pC2239, pC2240, pC2241, pC2242, pC2243, pC2244, pC2245, pC2246, pC2247, pC2248, pC2249, pC2250, pC2251, pC2252, pC2253, pC2254, pC2255, pC2256, pC2257, pC2258, pC2259, pC2260, pC2261, pC2262, pC2263, pC2264, pC2265, pC2266, pC2267, pC2268, pC2269, pC2270, pC2271, pC2272, pC2273, pC2274, pC2275, pC2276, pC2277, pC2278, pC2279, pC2280, pC2281, pC2282, pC2283, pC2284, pC2285, pC2286, pC2287, pC2288, pC2289, pC2290, pC2291, pC2292, pC2293, pC2294, pC2295, pC2296, pC2297, pC2298, pC2299, pC22100, pC22101, pC22102, pC22103, pC22104, pC22105, pC22106, pC22107, pC22108, pC22109, pC22110, pC22111, pC22112, pC22113, pC22114]) cC221
theorem kC222 : scC22.Cl (root true 36) := SC.runT_ok hC22 (by simp [kC221]) (by simp) cC222
theorem kC223 : scC22.Cl nC223 := SC.runT_ok hC22 (by simp) (by simp [pC22115, pC22116, pC22117, pC22118, pC22119]) cC223
theorem kC224 : scC22.Cl (root false 36) := SC.runT_ok hC22 (by simp [kC223]) (by simp) cC224

/-- The two first nodes of box C22. -/
theorem searchC22 : scC22.Cl (root true 36) ∧ scC22.Cl (root false 36) := ⟨kC222, kC224⟩

end KSums
