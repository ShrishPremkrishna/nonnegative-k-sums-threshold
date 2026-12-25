import KSums.TieSound
import KSums.TreeC131
import KSums.TreeC132
import KSums.TreeC133

/-! # The search tree of box C13, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC13 : nth scC13.h 0 = 0 := by decide +kernel

theorem topC13 : scC13.top 36 92 = true := by decide +kernel

theorem pC130 : scC13.TieOK qC130 := Prob.run_ok hC13 (by simp) rC130
theorem pC131 : scC13.TieOK qC131 := Prob.run_ok hC13 (by simp [pC130]) rC131
theorem pC132 : scC13.TieOK qC132 := Prob.run_ok hC13 (by simp) rC132
theorem pC133 : scC13.TieOK qC133 := Prob.run_ok hC13 (by simp) rC133
theorem pC134 : scC13.TieOK qC134 := Prob.run_ok hC13 (by simp) rC134
theorem pC135 : scC13.TieOK qC135 := Prob.run_ok hC13 (by simp [pC134]) rC135
theorem pC136 : scC13.TieOK qC136 := Prob.run_ok hC13 (by simp) rC136
theorem pC137 : scC13.TieOK qC137 := Prob.run_ok hC13 (by simp) rC137
theorem pC138 : scC13.TieOK qC138 := Prob.run_ok hC13 (by simp) rC138
theorem pC139 : scC13.TieOK qC139 := Prob.run_ok hC13 (by simp) rC139
theorem pC1310 : scC13.TieOK qC1310 := Prob.run_ok hC13 (by simp) rC1310
theorem pC1311 : scC13.TieOK qC1311 := Prob.run_ok hC13 (by simp [pC1310]) rC1311
theorem pC1312 : scC13.TieOK qC1312 := Prob.run_ok hC13 (by simp) rC1312
theorem pC1313 : scC13.TieOK qC1313 := Prob.run_ok hC13 (by simp) rC1313
theorem pC1314 : scC13.TieOK qC1314 := Prob.run_ok hC13 (by simp) rC1314
theorem pC1315 : scC13.TieOK qC1315 := Prob.run_ok hC13 (by simp) rC1315
theorem pC1316 : scC13.TieOK qC1316 := Prob.run_ok hC13 (by simp) rC1316
theorem pC1317 : scC13.TieOK qC1317 := Prob.run_ok hC13 (by simp) rC1317
theorem pC1318 : scC13.TieOK qC1318 := Prob.run_ok hC13 (by simp) rC1318
theorem pC1319 : scC13.TieOK qC1319 := Prob.run_ok hC13 (by simp) rC1319
theorem pC1320 : scC13.TieOK qC1320 := Prob.run_ok hC13 (by simp) rC1320
theorem pC1321 : scC13.TieOK qC1321 := Prob.run_ok hC13 (by simp [pC1320]) rC1321
theorem pC1322 : scC13.TieOK qC1322 := Prob.run_ok hC13 (by simp) rC1322
theorem pC1323 : scC13.TieOK qC1323 := Prob.run_ok hC13 (by simp) rC1323
theorem pC1324 : scC13.TieOK qC1324 := Prob.run_ok hC13 (by simp) rC1324
theorem pC1325 : scC13.TieOK qC1325 := Prob.run_ok hC13 (by simp) rC1325
theorem pC1326 : scC13.TieOK qC1326 := Prob.run_ok hC13 (by simp) rC1326
theorem pC1327 : scC13.TieOK qC1327 := Prob.run_ok hC13 (by simp) rC1327
theorem pC1328 : scC13.TieOK qC1328 := Prob.run_ok hC13 (by simp) rC1328
theorem pC1329 : scC13.TieOK qC1329 := Prob.run_ok hC13 (by simp) rC1329
theorem pC1330 : scC13.TieOK qC1330 := Prob.run_ok hC13 (by simp) rC1330
theorem pC1331 : scC13.TieOK qC1331 := Prob.run_ok hC13 (by simp) rC1331
theorem pC1332 : scC13.TieOK qC1332 := Prob.run_ok hC13 (by simp) rC1332
theorem pC1333 : scC13.TieOK qC1333 := Prob.run_ok hC13 (by simp) rC1333
theorem pC1334 : scC13.TieOK qC1334 := Prob.run_ok hC13 (by simp) rC1334
theorem pC1335 : scC13.TieOK qC1335 := Prob.run_ok hC13 (by simp) rC1335
theorem pC1336 : scC13.TieOK qC1336 := Prob.run_ok hC13 (by simp) rC1336
theorem pC1337 : scC13.TieOK qC1337 := Prob.run_ok hC13 (by simp) rC1337
theorem pC1338 : scC13.TieOK qC1338 := Prob.run_ok hC13 (by simp) rC1338
theorem pC1339 : scC13.TieOK qC1339 := Prob.run_ok hC13 (by simp) rC1339
theorem pC1340 : scC13.TieOK qC1340 := Prob.run_ok hC13 (by simp) rC1340
theorem pC1341 : scC13.TieOK qC1341 := Prob.run_ok hC13 (by simp) rC1341
theorem pC1342 : scC13.TieOK qC1342 := Prob.run_ok hC13 (by simp) rC1342
theorem pC1343 : scC13.TieOK qC1343 := Prob.run_ok hC13 (by simp) rC1343
theorem pC1344 : scC13.TieOK qC1344 := Prob.run_ok hC13 (by simp) rC1344
theorem pC1345 : scC13.TieOK qC1345 := Prob.run_ok hC13 (by simp) rC1345
theorem pC1346 : scC13.TieOK qC1346 := Prob.run_ok hC13 (by simp) rC1346
theorem pC1347 : scC13.TieOK qC1347 := Prob.run_ok hC13 (by simp) rC1347
theorem pC1348 : scC13.TieOK qC1348 := Prob.run_ok hC13 (by simp) rC1348
theorem pC1349 : scC13.TieOK qC1349 := Prob.run_ok hC13 (by simp) rC1349
theorem pC1350 : scC13.TieOK qC1350 := Prob.run_ok hC13 (by simp) rC1350
theorem pC1351 : scC13.TieOK qC1351 := Prob.run_ok hC13 (by simp) rC1351
theorem pC1352 : scC13.TieOK qC1352 := Prob.run_ok hC13 (by simp) rC1352
theorem pC1353 : scC13.TieOK qC1353 := Prob.run_ok hC13 (by simp) rC1353
theorem pC1354 : scC13.TieOK qC1354 := Prob.run_ok hC13 (by simp) rC1354
theorem pC1355 : scC13.TieOK qC1355 := Prob.run_ok hC13 (by simp) rC1355
theorem pC1356 : scC13.TieOK qC1356 := Prob.run_ok hC13 (by simp) rC1356
theorem pC1357 : scC13.TieOK qC1357 := Prob.run_ok hC13 (by simp) rC1357
theorem pC1358 : scC13.TieOK qC1358 := Prob.run_ok hC13 (by simp) rC1358
theorem pC1359 : scC13.TieOK qC1359 := Prob.run_ok hC13 (by simp) rC1359
theorem pC1360 : scC13.TieOK qC1360 := Prob.run_ok hC13 (by simp) rC1360
theorem pC1361 : scC13.TieOK qC1361 := Prob.run_ok hC13 (by simp) rC1361
theorem pC1362 : scC13.TieOK qC1362 := Prob.run_ok hC13 (by simp) rC1362
theorem pC1363 : scC13.TieOK qC1363 := Prob.run_ok hC13 (by simp) rC1363
theorem pC1364 : scC13.TieOK qC1364 := Prob.run_ok hC13 (by simp) rC1364
theorem pC1365 : scC13.TieOK qC1365 := Prob.run_ok hC13 (by simp) rC1365
theorem pC1366 : scC13.TieOK qC1366 := Prob.run_ok hC13 (by simp) rC1366
theorem pC1367 : scC13.TieOK qC1367 := Prob.run_ok hC13 (by simp) rC1367
theorem pC1368 : scC13.TieOK qC1368 := Prob.run_ok hC13 (by simp) rC1368
theorem pC1369 : scC13.TieOK qC1369 := Prob.run_ok hC13 (by simp) rC1369
theorem pC1370 : scC13.TieOK qC1370 := Prob.run_ok hC13 (by simp) rC1370
theorem pC1371 : scC13.TieOK qC1371 := Prob.run_ok hC13 (by simp) rC1371
theorem pC1372 : scC13.TieOK qC1372 := Prob.run_ok hC13 (by simp) rC1372
theorem pC1373 : scC13.TieOK qC1373 := Prob.run_ok hC13 (by simp) rC1373
theorem pC1374 : scC13.TieOK qC1374 := Prob.run_ok hC13 (by simp) rC1374
theorem pC1375 : scC13.TieOK qC1375 := Prob.run_ok hC13 (by simp) rC1375
theorem pC1376 : scC13.TieOK qC1376 := Prob.run_ok hC13 (by simp) rC1376
theorem pC1377 : scC13.TieOK qC1377 := Prob.run_ok hC13 (by simp) rC1377
theorem pC1378 : scC13.TieOK qC1378 := Prob.run_ok hC13 (by simp) rC1378
theorem pC1379 : scC13.TieOK qC1379 := Prob.run_ok hC13 (by simp) rC1379
theorem pC1380 : scC13.TieOK qC1380 := Prob.run_ok hC13 (by simp) rC1380
theorem pC1381 : scC13.TieOK qC1381 := Prob.run_ok hC13 (by simp) rC1381
theorem pC1382 : scC13.TieOK qC1382 := Prob.run_ok hC13 (by simp) rC1382
theorem pC1383 : scC13.TieOK qC1383 := Prob.run_ok hC13 (by simp) rC1383
theorem kC130 : scC13.Cl nC130 := SC.runT_ok hC13 (by simp) (by simp [pC131, pC132]) cC130
theorem kC131 : scC13.Cl nC131 := SC.runT_ok hC13 (by simp [kC130]) (by simp [pC133, pC135, pC136, pC137, pC138, pC139, pC1311, pC1312, pC1313, pC1314, pC1315, pC1316, pC1317, pC1318, pC1319, pC1321, pC1322, pC1323, pC1324, pC1325, pC1326, pC1327, pC1328, pC1329, pC1330, pC1331, pC1332, pC1333, pC1334, pC1335, pC1336, pC1337, pC1338, pC1339, pC1340, pC1341, pC1342, pC1343, pC1344, pC1345, pC1346, pC1347, pC1348, pC1349, pC1350, pC1351, pC1352, pC1353, pC1354, pC1355, pC1356, pC1357, pC1358, pC1359, pC1360, pC1361, pC1362, pC1363, pC1364, pC1365, pC1366, pC1367, pC1368, pC1369, pC1370, pC1371, pC1372, pC1373, pC1374, pC1375, pC1376, pC1377, pC1378]) cC131
theorem kC132 : scC13.Cl (root true 36) := SC.runT_ok hC13 (by simp [kC131]) (by simp) cC132
theorem kC133 : scC13.Cl nC133 := SC.runT_ok hC13 (by simp) (by simp [pC1379, pC1380, pC1381, pC1382, pC1383]) cC133
theorem kC134 : scC13.Cl (root false 36) := SC.runT_ok hC13 (by simp [kC133]) (by simp) cC134

/-- The two first nodes of box C13. -/
theorem searchC13 : scC13.Cl (root true 36) ∧ scC13.Cl (root false 36) := ⟨kC132, kC134⟩

end KSums
