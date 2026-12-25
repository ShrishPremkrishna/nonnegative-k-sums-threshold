import KSums.TieSound
import KSums.TreeC231
import KSums.TreeC232
import KSums.TreeC233

/-! # The search tree of box C23, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC23 : nth scC23.h 0 = 0 := by decide +kernel

theorem topC23 : scC23.top 36 92 = true := by decide +kernel

theorem pC230 : scC23.TieOK qC230 := Prob.run_ok hC23 (by simp) rC230
theorem pC231 : scC23.TieOK qC231 := Prob.run_ok hC23 (by simp [pC230]) rC231
theorem pC232 : scC23.TieOK qC232 := Prob.run_ok hC23 (by simp) rC232
theorem pC233 : scC23.TieOK qC233 := Prob.run_ok hC23 (by simp) rC233
theorem pC234 : scC23.TieOK qC234 := Prob.run_ok hC23 (by simp) rC234
theorem pC235 : scC23.TieOK qC235 := Prob.run_ok hC23 (by simp) rC235
theorem pC236 : scC23.TieOK qC236 := Prob.run_ok hC23 (by simp [pC235]) rC236
theorem pC237 : scC23.TieOK qC237 := Prob.run_ok hC23 (by simp) rC237
theorem pC238 : scC23.TieOK qC238 := Prob.run_ok hC23 (by simp) rC238
theorem pC239 : scC23.TieOK qC239 := Prob.run_ok hC23 (by simp) rC239
theorem pC2310 : scC23.TieOK qC2310 := Prob.run_ok hC23 (by simp) rC2310
theorem pC2311 : scC23.TieOK qC2311 := Prob.run_ok hC23 (by simp) rC2311
theorem pC2312 : scC23.TieOK qC2312 := Prob.run_ok hC23 (by simp) rC2312
theorem pC2313 : scC23.TieOK qC2313 := Prob.run_ok hC23 (by simp) rC2313
theorem pC2314 : scC23.TieOK qC2314 := Prob.run_ok hC23 (by simp) rC2314
theorem pC2315 : scC23.TieOK qC2315 := Prob.run_ok hC23 (by simp) rC2315
theorem pC2316 : scC23.TieOK qC2316 := Prob.run_ok hC23 (by simp) rC2316
theorem pC2317 : scC23.TieOK qC2317 := Prob.run_ok hC23 (by simp) rC2317
theorem pC2318 : scC23.TieOK qC2318 := Prob.run_ok hC23 (by simp) rC2318
theorem pC2319 : scC23.TieOK qC2319 := Prob.run_ok hC23 (by simp) rC2319
theorem pC2320 : scC23.TieOK qC2320 := Prob.run_ok hC23 (by simp) rC2320
theorem pC2321 : scC23.TieOK qC2321 := Prob.run_ok hC23 (by simp) rC2321
theorem pC2322 : scC23.TieOK qC2322 := Prob.run_ok hC23 (by simp) rC2322
theorem pC2323 : scC23.TieOK qC2323 := Prob.run_ok hC23 (by simp) rC2323
theorem pC2324 : scC23.TieOK qC2324 := Prob.run_ok hC23 (by simp) rC2324
theorem pC2325 : scC23.TieOK qC2325 := Prob.run_ok hC23 (by simp) rC2325
theorem pC2326 : scC23.TieOK qC2326 := Prob.run_ok hC23 (by simp) rC2326
theorem pC2327 : scC23.TieOK qC2327 := Prob.run_ok hC23 (by simp [pC2326]) rC2327
theorem pC2328 : scC23.TieOK qC2328 := Prob.run_ok hC23 (by simp) rC2328
theorem pC2329 : scC23.TieOK qC2329 := Prob.run_ok hC23 (by simp) rC2329
theorem pC2330 : scC23.TieOK qC2330 := Prob.run_ok hC23 (by simp) rC2330
theorem pC2331 : scC23.TieOK qC2331 := Prob.run_ok hC23 (by simp) rC2331
theorem pC2332 : scC23.TieOK qC2332 := Prob.run_ok hC23 (by simp) rC2332
theorem pC2333 : scC23.TieOK qC2333 := Prob.run_ok hC23 (by simp) rC2333
theorem pC2334 : scC23.TieOK qC2334 := Prob.run_ok hC23 (by simp) rC2334
theorem pC2335 : scC23.TieOK qC2335 := Prob.run_ok hC23 (by simp) rC2335
theorem pC2336 : scC23.TieOK qC2336 := Prob.run_ok hC23 (by simp) rC2336
theorem pC2337 : scC23.TieOK qC2337 := Prob.run_ok hC23 (by simp) rC2337
theorem pC2338 : scC23.TieOK qC2338 := Prob.run_ok hC23 (by simp) rC2338
theorem pC2339 : scC23.TieOK qC2339 := Prob.run_ok hC23 (by simp) rC2339
theorem pC2340 : scC23.TieOK qC2340 := Prob.run_ok hC23 (by simp [pC2339]) rC2340
theorem pC2341 : scC23.TieOK qC2341 := Prob.run_ok hC23 (by simp) rC2341
theorem pC2342 : scC23.TieOK qC2342 := Prob.run_ok hC23 (by simp) rC2342
theorem pC2343 : scC23.TieOK qC2343 := Prob.run_ok hC23 (by simp) rC2343
theorem pC2344 : scC23.TieOK qC2344 := Prob.run_ok hC23 (by simp) rC2344
theorem pC2345 : scC23.TieOK qC2345 := Prob.run_ok hC23 (by simp) rC2345
theorem pC2346 : scC23.TieOK qC2346 := Prob.run_ok hC23 (by simp) rC2346
theorem pC2347 : scC23.TieOK qC2347 := Prob.run_ok hC23 (by simp) rC2347
theorem pC2348 : scC23.TieOK qC2348 := Prob.run_ok hC23 (by simp) rC2348
theorem pC2349 : scC23.TieOK qC2349 := Prob.run_ok hC23 (by simp [pC2348]) rC2349
theorem pC2350 : scC23.TieOK qC2350 := Prob.run_ok hC23 (by simp) rC2350
theorem pC2351 : scC23.TieOK qC2351 := Prob.run_ok hC23 (by simp) rC2351
theorem pC2352 : scC23.TieOK qC2352 := Prob.run_ok hC23 (by simp) rC2352
theorem pC2353 : scC23.TieOK qC2353 := Prob.run_ok hC23 (by simp) rC2353
theorem pC2354 : scC23.TieOK qC2354 := Prob.run_ok hC23 (by simp) rC2354
theorem pC2355 : scC23.TieOK qC2355 := Prob.run_ok hC23 (by simp) rC2355
theorem pC2356 : scC23.TieOK qC2356 := Prob.run_ok hC23 (by simp) rC2356
theorem pC2357 : scC23.TieOK qC2357 := Prob.run_ok hC23 (by simp) rC2357
theorem pC2358 : scC23.TieOK qC2358 := Prob.run_ok hC23 (by simp) rC2358
theorem pC2359 : scC23.TieOK qC2359 := Prob.run_ok hC23 (by simp) rC2359
theorem pC2360 : scC23.TieOK qC2360 := Prob.run_ok hC23 (by simp) rC2360
theorem pC2361 : scC23.TieOK qC2361 := Prob.run_ok hC23 (by simp [pC2360]) rC2361
theorem pC2362 : scC23.TieOK qC2362 := Prob.run_ok hC23 (by simp) rC2362
theorem pC2363 : scC23.TieOK qC2363 := Prob.run_ok hC23 (by simp [pC2362]) rC2363
theorem pC2364 : scC23.TieOK qC2364 := Prob.run_ok hC23 (by simp) rC2364
theorem pC2365 : scC23.TieOK qC2365 := Prob.run_ok hC23 (by simp) rC2365
theorem pC2366 : scC23.TieOK qC2366 := Prob.run_ok hC23 (by simp) rC2366
theorem pC2367 : scC23.TieOK qC2367 := Prob.run_ok hC23 (by simp [pC2366]) rC2367
theorem pC2368 : scC23.TieOK qC2368 := Prob.run_ok hC23 (by simp) rC2368
theorem pC2369 : scC23.TieOK qC2369 := Prob.run_ok hC23 (by simp) rC2369
theorem pC2370 : scC23.TieOK qC2370 := Prob.run_ok hC23 (by simp [pC2369]) rC2370
theorem pC2371 : scC23.TieOK qC2371 := Prob.run_ok hC23 (by simp) rC2371
theorem pC2372 : scC23.TieOK qC2372 := Prob.run_ok hC23 (by simp [pC2371]) rC2372
theorem pC2373 : scC23.TieOK qC2373 := Prob.run_ok hC23 (by simp) rC2373
theorem pC2374 : scC23.TieOK qC2374 := Prob.run_ok hC23 (by simp) rC2374
theorem pC2375 : scC23.TieOK qC2375 := Prob.run_ok hC23 (by simp) rC2375
theorem pC2376 : scC23.TieOK qC2376 := Prob.run_ok hC23 (by simp [pC2375]) rC2376
theorem pC2377 : scC23.TieOK qC2377 := Prob.run_ok hC23 (by simp) rC2377
theorem pC2378 : scC23.TieOK qC2378 := Prob.run_ok hC23 (by simp) rC2378
theorem pC2379 : scC23.TieOK qC2379 := Prob.run_ok hC23 (by simp [pC2378]) rC2379
theorem pC2380 : scC23.TieOK qC2380 := Prob.run_ok hC23 (by simp) rC2380
theorem pC2381 : scC23.TieOK qC2381 := Prob.run_ok hC23 (by simp [pC2380]) rC2381
theorem pC2382 : scC23.TieOK qC2382 := Prob.run_ok hC23 (by simp) rC2382
theorem pC2383 : scC23.TieOK qC2383 := Prob.run_ok hC23 (by simp [pC2382]) rC2383
theorem pC2384 : scC23.TieOK qC2384 := Prob.run_ok hC23 (by simp) rC2384
theorem pC2385 : scC23.TieOK qC2385 := Prob.run_ok hC23 (by simp) rC2385
theorem pC2386 : scC23.TieOK qC2386 := Prob.run_ok hC23 (by simp [pC2385]) rC2386
theorem pC2387 : scC23.TieOK qC2387 := Prob.run_ok hC23 (by simp) rC2387
theorem pC2388 : scC23.TieOK qC2388 := Prob.run_ok hC23 (by simp) rC2388
theorem pC2389 : scC23.TieOK qC2389 := Prob.run_ok hC23 (by simp) rC2389
theorem pC2390 : scC23.TieOK qC2390 := Prob.run_ok hC23 (by simp) rC2390
theorem pC2391 : scC23.TieOK qC2391 := Prob.run_ok hC23 (by simp) rC2391
theorem pC2392 : scC23.TieOK qC2392 := Prob.run_ok hC23 (by simp) rC2392
theorem pC2393 : scC23.TieOK qC2393 := Prob.run_ok hC23 (by simp [pC2392]) rC2393
theorem pC2394 : scC23.TieOK qC2394 := Prob.run_ok hC23 (by simp) rC2394
theorem pC2395 : scC23.TieOK qC2395 := Prob.run_ok hC23 (by simp) rC2395
theorem pC2396 : scC23.TieOK qC2396 := Prob.run_ok hC23 (by simp) rC2396
theorem pC2397 : scC23.TieOK qC2397 := Prob.run_ok hC23 (by simp) rC2397
theorem pC2398 : scC23.TieOK qC2398 := Prob.run_ok hC23 (by simp) rC2398
theorem pC2399 : scC23.TieOK qC2399 := Prob.run_ok hC23 (by simp) rC2399
theorem pC23100 : scC23.TieOK qC23100 := Prob.run_ok hC23 (by simp) rC23100
theorem pC23101 : scC23.TieOK qC23101 := Prob.run_ok hC23 (by simp) rC23101
theorem pC23102 : scC23.TieOK qC23102 := Prob.run_ok hC23 (by simp) rC23102
theorem pC23103 : scC23.TieOK qC23103 := Prob.run_ok hC23 (by simp) rC23103
theorem pC23104 : scC23.TieOK qC23104 := Prob.run_ok hC23 (by simp) rC23104
theorem pC23105 : scC23.TieOK qC23105 := Prob.run_ok hC23 (by simp) rC23105
theorem kC230 : scC23.Cl nC230 := SC.runT_ok hC23 (by simp) (by simp [pC237, pC238, pC239, pC2310, pC2311, pC2312, pC2313, pC2314, pC2315, pC2316, pC2317, pC2318, pC2319, pC2320, pC2321, pC2322, pC2323, pC2324, pC2325, pC2327]) cC230
theorem kC231 : scC23.Cl nC231 := SC.runT_ok hC23 (by simp) (by simp [pC2329, pC237, pC2330, pC238, pC2331, pC2332, pC239, pC2311, pC2333, pC2314, pC2315, pC2334, pC2335, pC2336]) cC231
theorem kC232 : scC23.Cl nC232 := SC.runT_ok hC23 (by simp) (by simp [pC2341, pC2342, pC2343, pC2344, pC2345, pC2346, pC2347, pC2328]) cC232
theorem kC233 : scC23.Cl nC233 := SC.runT_ok hC23 (by simp [kC230, kC231, kC232]) (by simp [pC231, pC232, pC233, pC234, pC236, pC2328, pC2319, pC2315, pC2320, pC2322, pC2337, pC2338, pC2325, pC2340]) cC233
theorem kC234 : scC23.Cl (root true 36) := SC.runT_ok hC23 (by simp [kC233]) (by simp) cC234
theorem kC235 : scC23.Cl nC235 := SC.runT_ok hC23 (by simp) (by simp [pC2349, pC2350, pC2351, pC2352, pC2353, pC2354, pC2355, pC2356, pC2357, pC2358, pC2359, pC2361, pC2363, pC2364, pC2365, pC2367, pC2368, pC2370, pC2372, pC2373, pC2374, pC2376, pC2377, pC2379, pC2381, pC2383, pC2384, pC2386, pC2387, pC2388, pC2389, pC2390, pC2391, pC2393, pC2394, pC2395, pC2396, pC2397, pC2398, pC2399, pC23100, pC23101]) cC235
theorem kC236 : scC23.Cl (root false 36) := SC.runT_ok hC23 (by simp [kC235]) (by simp [pC23102, pC2397, pC23103, pC2399, pC23104, pC23105]) cC236

/-- The two first nodes of box C23. -/
theorem searchC23 : scC23.Cl (root true 36) ∧ scC23.Cl (root false 36) := ⟨kC234, kC236⟩

end KSums
