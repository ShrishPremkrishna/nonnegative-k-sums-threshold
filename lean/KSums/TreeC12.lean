import KSums.TieSound
import KSums.TreeC121
import KSums.TreeC122
import KSums.TreeC123

/-! # The search tree of box C12, its pieces put together, written by `kernel2/gentree.py` -/

namespace KSums

theorem hC12 : nth scC12.h 0 = 0 := by decide +kernel

theorem topC12 : scC12.top 36 92 = true := by decide +kernel

theorem pC120 : scC12.TieOK qC120 := Prob.run_ok hC12 (by simp) rC120
theorem pC121 : scC12.TieOK qC121 := Prob.run_ok hC12 (by simp [pC120]) rC121
theorem pC122 : scC12.TieOK qC122 := Prob.run_ok hC12 (by simp) rC122
theorem pC123 : scC12.TieOK qC123 := Prob.run_ok hC12 (by simp) rC123
theorem pC124 : scC12.TieOK qC124 := Prob.run_ok hC12 (by simp) rC124
theorem pC125 : scC12.TieOK qC125 := Prob.run_ok hC12 (by simp [pC124]) rC125
theorem pC126 : scC12.TieOK qC126 := Prob.run_ok hC12 (by simp) rC126
theorem pC127 : scC12.TieOK qC127 := Prob.run_ok hC12 (by simp) rC127
theorem pC128 : scC12.TieOK qC128 := Prob.run_ok hC12 (by simp) rC128
theorem pC129 : scC12.TieOK qC129 := Prob.run_ok hC12 (by simp) rC129
theorem pC1210 : scC12.TieOK qC1210 := Prob.run_ok hC12 (by simp) rC1210
theorem pC1211 : scC12.TieOK qC1211 := Prob.run_ok hC12 (by simp) rC1211
theorem pC1212 : scC12.TieOK qC1212 := Prob.run_ok hC12 (by simp) rC1212
theorem pC1213 : scC12.TieOK qC1213 := Prob.run_ok hC12 (by simp) rC1213
theorem pC1214 : scC12.TieOK qC1214 := Prob.run_ok hC12 (by simp) rC1214
theorem pC1215 : scC12.TieOK qC1215 := Prob.run_ok hC12 (by simp) rC1215
theorem pC1216 : scC12.TieOK qC1216 := Prob.run_ok hC12 (by simp) rC1216
theorem pC1217 : scC12.TieOK qC1217 := Prob.run_ok hC12 (by simp) rC1217
theorem pC1218 : scC12.TieOK qC1218 := Prob.run_ok hC12 (by simp) rC1218
theorem pC1219 : scC12.TieOK qC1219 := Prob.run_ok hC12 (by simp) rC1219
theorem pC1220 : scC12.TieOK qC1220 := Prob.run_ok hC12 (by simp) rC1220
theorem pC1221 : scC12.TieOK qC1221 := Prob.run_ok hC12 (by simp) rC1221
theorem pC1222 : scC12.TieOK qC1222 := Prob.run_ok hC12 (by simp) rC1222
theorem pC1223 : scC12.TieOK qC1223 := Prob.run_ok hC12 (by simp) rC1223
theorem pC1224 : scC12.TieOK qC1224 := Prob.run_ok hC12 (by simp) rC1224
theorem pC1225 : scC12.TieOK qC1225 := Prob.run_ok hC12 (by simp) rC1225
theorem pC1226 : scC12.TieOK qC1226 := Prob.run_ok hC12 (by simp) rC1226
theorem pC1227 : scC12.TieOK qC1227 := Prob.run_ok hC12 (by simp) rC1227
theorem pC1228 : scC12.TieOK qC1228 := Prob.run_ok hC12 (by simp) rC1228
theorem pC1229 : scC12.TieOK qC1229 := Prob.run_ok hC12 (by simp) rC1229
theorem pC1230 : scC12.TieOK qC1230 := Prob.run_ok hC12 (by simp) rC1230
theorem pC1231 : scC12.TieOK qC1231 := Prob.run_ok hC12 (by simp) rC1231
theorem pC1232 : scC12.TieOK qC1232 := Prob.run_ok hC12 (by simp) rC1232
theorem pC1233 : scC12.TieOK qC1233 := Prob.run_ok hC12 (by simp) rC1233
theorem pC1234 : scC12.TieOK qC1234 := Prob.run_ok hC12 (by simp) rC1234
theorem pC1235 : scC12.TieOK qC1235 := Prob.run_ok hC12 (by simp) rC1235
theorem pC1236 : scC12.TieOK qC1236 := Prob.run_ok hC12 (by simp) rC1236
theorem pC1237 : scC12.TieOK qC1237 := Prob.run_ok hC12 (by simp) rC1237
theorem pC1238 : scC12.TieOK qC1238 := Prob.run_ok hC12 (by simp) rC1238
theorem pC1239 : scC12.TieOK qC1239 := Prob.run_ok hC12 (by simp) rC1239
theorem pC1240 : scC12.TieOK qC1240 := Prob.run_ok hC12 (by simp) rC1240
theorem pC1241 : scC12.TieOK qC1241 := Prob.run_ok hC12 (by simp) rC1241
theorem pC1242 : scC12.TieOK qC1242 := Prob.run_ok hC12 (by simp) rC1242
theorem pC1243 : scC12.TieOK qC1243 := Prob.run_ok hC12 (by simp) rC1243
theorem pC1244 : scC12.TieOK qC1244 := Prob.run_ok hC12 (by simp) rC1244
theorem pC1245 : scC12.TieOK qC1245 := Prob.run_ok hC12 (by simp) rC1245
theorem pC1246 : scC12.TieOK qC1246 := Prob.run_ok hC12 (by simp) rC1246
theorem pC1247 : scC12.TieOK qC1247 := Prob.run_ok hC12 (by simp) rC1247
theorem pC1248 : scC12.TieOK qC1248 := Prob.run_ok hC12 (by simp) rC1248
theorem pC1249 : scC12.TieOK qC1249 := Prob.run_ok hC12 (by simp) rC1249
theorem pC1250 : scC12.TieOK qC1250 := Prob.run_ok hC12 (by simp) rC1250
theorem pC1251 : scC12.TieOK qC1251 := Prob.run_ok hC12 (by simp) rC1251
theorem pC1252 : scC12.TieOK qC1252 := Prob.run_ok hC12 (by simp) rC1252
theorem pC1253 : scC12.TieOK qC1253 := Prob.run_ok hC12 (by simp) rC1253
theorem pC1254 : scC12.TieOK qC1254 := Prob.run_ok hC12 (by simp) rC1254
theorem pC1255 : scC12.TieOK qC1255 := Prob.run_ok hC12 (by simp) rC1255
theorem pC1256 : scC12.TieOK qC1256 := Prob.run_ok hC12 (by simp) rC1256
theorem pC1257 : scC12.TieOK qC1257 := Prob.run_ok hC12 (by simp) rC1257
theorem pC1258 : scC12.TieOK qC1258 := Prob.run_ok hC12 (by simp) rC1258
theorem pC1259 : scC12.TieOK qC1259 := Prob.run_ok hC12 (by simp) rC1259
theorem pC1260 : scC12.TieOK qC1260 := Prob.run_ok hC12 (by simp) rC1260
theorem pC1261 : scC12.TieOK qC1261 := Prob.run_ok hC12 (by simp) rC1261
theorem pC1262 : scC12.TieOK qC1262 := Prob.run_ok hC12 (by simp) rC1262
theorem pC1263 : scC12.TieOK qC1263 := Prob.run_ok hC12 (by simp) rC1263
theorem pC1264 : scC12.TieOK qC1264 := Prob.run_ok hC12 (by simp) rC1264
theorem pC1265 : scC12.TieOK qC1265 := Prob.run_ok hC12 (by simp) rC1265
theorem pC1266 : scC12.TieOK qC1266 := Prob.run_ok hC12 (by simp) rC1266
theorem pC1267 : scC12.TieOK qC1267 := Prob.run_ok hC12 (by simp) rC1267
theorem pC1268 : scC12.TieOK qC1268 := Prob.run_ok hC12 (by simp) rC1268
theorem pC1269 : scC12.TieOK qC1269 := Prob.run_ok hC12 (by simp) rC1269
theorem pC1270 : scC12.TieOK qC1270 := Prob.run_ok hC12 (by simp) rC1270
theorem pC1271 : scC12.TieOK qC1271 := Prob.run_ok hC12 (by simp) rC1271
theorem pC1272 : scC12.TieOK qC1272 := Prob.run_ok hC12 (by simp) rC1272
theorem pC1273 : scC12.TieOK qC1273 := Prob.run_ok hC12 (by simp) rC1273
theorem pC1274 : scC12.TieOK qC1274 := Prob.run_ok hC12 (by simp) rC1274
theorem pC1275 : scC12.TieOK qC1275 := Prob.run_ok hC12 (by simp) rC1275
theorem pC1276 : scC12.TieOK qC1276 := Prob.run_ok hC12 (by simp) rC1276
theorem pC1277 : scC12.TieOK qC1277 := Prob.run_ok hC12 (by simp) rC1277
theorem pC1278 : scC12.TieOK qC1278 := Prob.run_ok hC12 (by simp) rC1278
theorem pC1279 : scC12.TieOK qC1279 := Prob.run_ok hC12 (by simp) rC1279
theorem pC1280 : scC12.TieOK qC1280 := Prob.run_ok hC12 (by simp) rC1280
theorem pC1281 : scC12.TieOK qC1281 := Prob.run_ok hC12 (by simp) rC1281
theorem pC1282 : scC12.TieOK qC1282 := Prob.run_ok hC12 (by simp) rC1282
theorem pC1283 : scC12.TieOK qC1283 := Prob.run_ok hC12 (by simp) rC1283
theorem pC1284 : scC12.TieOK qC1284 := Prob.run_ok hC12 (by simp) rC1284
theorem pC1285 : scC12.TieOK qC1285 := Prob.run_ok hC12 (by simp) rC1285
theorem pC1286 : scC12.TieOK qC1286 := Prob.run_ok hC12 (by simp) rC1286
theorem pC1287 : scC12.TieOK qC1287 := Prob.run_ok hC12 (by simp) rC1287
theorem pC1288 : scC12.TieOK qC1288 := Prob.run_ok hC12 (by simp) rC1288
theorem pC1289 : scC12.TieOK qC1289 := Prob.run_ok hC12 (by simp) rC1289
theorem pC1290 : scC12.TieOK qC1290 := Prob.run_ok hC12 (by simp) rC1290
theorem pC1291 : scC12.TieOK qC1291 := Prob.run_ok hC12 (by simp) rC1291
theorem pC1292 : scC12.TieOK qC1292 := Prob.run_ok hC12 (by simp) rC1292
theorem pC1293 : scC12.TieOK qC1293 := Prob.run_ok hC12 (by simp) rC1293
theorem kC120 : scC12.Cl nC120 := SC.runT_ok hC12 (by simp) (by simp [pC121, pC122]) cC120
theorem kC121 : scC12.Cl nC121 := SC.runT_ok hC12 (by simp [kC120]) (by simp [pC123, pC125, pC126, pC127, pC128, pC129, pC1210, pC1211, pC1212, pC1213, pC1214, pC1215, pC1216, pC1217, pC1218, pC1219, pC1220, pC1221, pC1222, pC1223, pC1224, pC1225, pC1226, pC1227, pC1228, pC1229, pC1230, pC1231, pC1232, pC1233, pC1234, pC1235, pC1236, pC1237, pC1238, pC1239, pC1240, pC1241, pC1242, pC1243, pC1244, pC1245, pC1246, pC1247, pC1248, pC1249, pC1250, pC1251, pC1252, pC1253, pC1254, pC1255, pC1256, pC1257, pC1258, pC1259, pC1260, pC1261, pC1262, pC1263, pC1264, pC1265, pC1266, pC1267, pC1268, pC1269, pC1270, pC1271, pC1272, pC1273, pC1274, pC1275, pC1276, pC1277, pC1278, pC1279, pC1280, pC1281, pC1282, pC1283, pC1284, pC1285, pC1286, pC1287, pC1288]) cC121
theorem kC122 : scC12.Cl (root true 36) := SC.runT_ok hC12 (by simp [kC121]) (by simp) cC122
theorem kC123 : scC12.Cl (root false 36) := SC.runT_ok hC12 (by simp) (by simp [pC1289, pC1290, pC1291, pC1292, pC1293]) cC123

/-- The two first nodes of box C12. -/
theorem searchC12 : scC12.Cl (root true 36) ∧ scC12.Cl (root false 36) := ⟨kC122, kC123⟩

end KSums
