import KSums.TreeText
import KSums.DataC12

/-! # The search of box C12: constants, nodes and tie problems, written by `kernel2/gentree.py` -/

namespace KSums

set_option maxRecDepth 100000

def scC12 : SC := ⟨tabC12.g, tabC12.p₁, tabC12.p₂, tabC12.h, tabC12.W, 20119, 7090, 0⟩

def qC120 : Prob := ⟨2, bs% "n n n n f 50 v 64647 n v 64453 v 64676 n n v 0 f 53 n v 0 v 64547 n n n v 0 v 19565 n f 27 v 64676 n n v 0 v 0 n v 0 f 20", [false, false, true, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC121 : Prob := ⟨3, bs% "n n n n f 500 v 64647 n v 64453 v 64676 n n v 0 f 530 n f 503 v 64547 n n n v 0 v 19565 n f 270 v 64676 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC122 : Prob := ⟨3, bs% "n n n n f 500 v 64676 n v 64500 v 64676 n n v 0 f 530 n f 503 v 64588 n n n v 0 f 207 n f 270 v 64588 n n v 0 v 0 n v 0 f 200", [false, false, true, true], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC123 : Prob := ⟨2, bs% "n n n n f 50 v 64676 n v 0 f 53 n n v 64382 v 64676 n v 0 v 64397 n n n v 0 v 32542 n v 0 v 0 n n f 27 v 64588 n v 0 f 20", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC124 : Prob := ⟨2, bs% "n n n n f 50 v 64609 n v 0 f 53 n n v 64415 v 64676 n v 0 v 64500 n n n v 0 v 19565 n v 0 v 0 n n f 27 v 64676 n v 0 f 20", [false, true, false, true], [[1, 0, 0], [0, 1, 0]]⟩
def qC125 : Prob := ⟨3, bs% "n n n n f 500 v 64609 n v 0 f 530 n n v 64415 v 64676 n f 503 v 64500 n n n v 0 v 19565 n v 0 v 0 n n f 270 v 64676 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC126 : Prob := ⟨3, bs% "n n n n f 500 v 64676 n v 0 f 530 n n v 64500 v 64676 n f 503 v 64588 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64588 n v 0 f 200", [false, true, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC127 : Prob := ⟨2, bs% "n n n n f 50 v 64384 n v 0 f 53 n n v 0 v 19661 n v 0 v 0 n n n v 64283 v 64676 n v 0 v 64302 n n f 27 v 64365 n v 0 f 20", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC128 : Prob := ⟨3, bs% "n n n n f 500 v 64395 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64302 v 64676 n f 207 v 64322 n n f 270 v 64322 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC129 : Prob := ⟨3, bs% "n n n n f 500 v 64384 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64347 v 64676 n f 207 v 64365 n n f 270 v 64365 n v 0 f 200", [true, false, false, true], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1210 : Prob := ⟨1, bs% "n n f 5 v 64676 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1211 : Prob := ⟨1, bs% "n n f 5 v 64555 n v 0 f 2", [false, true], [[1, 1]]⟩
def qC1212 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63544 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1213 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1214 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63566 n n v 0 v 64354 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1215 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63558 n n v 0 v 64353 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1216 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63548 n n v 0 v 64350 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1217 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63544 n n v 0 v 64344 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1218 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63566 n n v 0 v 64328 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1219 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63566 n n v 0 v 64330 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1220 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63558 n n v 0 v 64329 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1221 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63548 n n v 0 v 64329 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1222 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63544 n n v 0 v 64324 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1223 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63513 n n v 0 v 64325 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1224 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63548 n n v 0 v 64436 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1225 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63548 n n v 0 v 64404 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1226 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63548 n n v 0 v 64401 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1227 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63547 n n v 0 v 64401 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1228 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63509 n n v 0 v 64401 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1229 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63547 n n v 0 v 64648 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1230 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63544 n n v 0 v 64640 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1231 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63547 n n v 0 v 64600 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1232 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63547 n n v 0 v 64590 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1233 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63544 n n v 0 v 64592 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1234 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64575 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1235 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63532 n n v 0 v 64607 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1236 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64592 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1237 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64584 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1238 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64584 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1239 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64577 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1240 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63547 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1241 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63525 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1242 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63509 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1243 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63532 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1244 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64676 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1245 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63522 n n v 0 v 64641 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1246 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64634 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1247 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63548 n n v 0 v 64540 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1248 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63547 n n v 0 v 64540 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1249 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64507 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1250 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63513 n n v 0 v 64439 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1251 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63525 n n v 0 v 64543 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1252 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64526 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1253 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64534 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1254 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63536 n n v 0 v 64415 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1255 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64431 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1256 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63095 n n v 0 v 64365 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1257 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63509 n n v 0 v 64346 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1258 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64366 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1259 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64344 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1260 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64343 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1261 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63539 n n v 0 v 64344 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1262 : Prob := ⟨1, bs% "n n n f 5 v 64489 n v 0 v 63566 n n v 0 v 64255 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1263 : Prob := ⟨1, bs% "n n n f 5 v 64551 n v 0 v 63566 n n v 0 v 64273 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1264 : Prob := ⟨1, bs% "n n n f 5 v 64551 n v 0 v 63558 n n v 0 v 64273 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1265 : Prob := ⟨1, bs% "n n n f 5 v 64543 n v 0 v 63558 n n v 0 v 64271 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1266 : Prob := ⟨1, bs% "n n n f 5 v 64491 n v 0 v 63532 n n v 0 v 64255 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1267 : Prob := ⟨1, bs% "n n n f 5 v 64436 n v 0 v 63577 n n v 0 v 64238 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1268 : Prob := ⟨1, bs% "n n n f 5 v 64412 n v 0 v 63542 n n v 0 v 64222 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1269 : Prob := ⟨1, bs% "n n n f 5 v 64400 n v 0 v 63457 n n v 0 v 64187 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1270 : Prob := ⟨1, bs% "n n n f 5 v 64413 n v 0 v 63509 n n v 0 v 64225 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1271 : Prob := ⟨1, bs% "n n n f 5 v 64467 n v 0 v 63532 n n v 0 v 64248 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1272 : Prob := ⟨1, bs% "n n n f 5 v 64462 n v 0 v 63542 n n v 0 v 64246 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1273 : Prob := ⟨1, bs% "n n n f 5 v 64460 n v 0 v 63542 n n v 0 v 64245 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1274 : Prob := ⟨1, bs% "n n n f 5 v 64491 n v 0 v 63542 n n v 0 v 64255 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1275 : Prob := ⟨1, bs% "n n n f 5 v 64498 n v 0 v 63300 n n v 0 v 64257 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1276 : Prob := ⟨1, bs% "n n n f 5 v 64652 n v 0 v 63513 n n v 0 v 64306 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1277 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64323 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1278 : Prob := ⟨1, bs% "n n n f 5 v 64676 n v 0 v 63542 n n v 0 v 64324 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1279 : Prob := ⟨1, bs% "n n n f 5 v 64647 n v 0 v 63542 n n v 0 v 64304 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1280 : Prob := ⟨1, bs% "n n n f 5 v 64643 n v 0 v 63542 n n v 0 v 64303 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1281 : Prob := ⟨1, bs% "n n n f 5 v 64640 n v 0 v 63539 n n v 0 v 64302 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1282 : Prob := ⟨1, bs% "n n n f 5 v 64650 n v 0 v 63542 n n v 0 v 64305 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1283 : Prob := ⟨1, bs% "n n n f 5 v 64398 n v 0 v 63539 n n v 0 v 64182 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1284 : Prob := ⟨1, bs% "n n n f 5 v 64398 n v 0 v 63542 n n v 0 v 64179 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1285 : Prob := ⟨1, bs% "n n n f 5 v 64398 n v 0 v 63542 n n v 0 v 64178 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1286 : Prob := ⟨1, bs% "n n n f 5 v 64400 n v 0 v 63542 n n v 0 v 64187 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1287 : Prob := ⟨1, bs% "n n n f 5 v 64400 n v 0 v 63542 n n v 0 v 64186 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1288 : Prob := ⟨1, bs% "n n n f 5 v 64397 n v 0 v 63888 n n v 0 v 63888 n v 0 f 2", [false, false, true], [[1, 1, 1]]⟩
def qC1289 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64676 f 53 n n v 64676 v 0 n v 64676 v 64641 n n n v 0 v 0 n v 19576 v 0 n n f 27 v 0 n v 64676 f 20", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1290 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64676 f 530 n n v 64676 f 503 n v 64676 v 64676 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64676 f 200", [false, true, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1291 : Prob := ⟨2, bs% "n n n n f 50 v 0 n v 64676 f 53 n n v 0 v 0 n v 19530 v 0 n n n v 64462 v 0 n v 64676 v 64388 n n f 27 v 0 n v 64648 f 20", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1292 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 64676 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64676 f 207 n v 64676 v 64563 n n f 270 v 0 n v 64648 f 200", [true, false, true, false], [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1293 : Prob := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64671 f 530 n f 503 v 0 n n n v 64586 f 207 n f 270 v 0 n n v 64676 v 64487 n v 64532 f 200", [true, true, false, false], [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC120 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9277129359360, 1099511627776⟩
def nC121 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩

end KSums
