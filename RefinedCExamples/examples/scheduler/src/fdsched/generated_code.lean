import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.scheduler.src.fdsched.generated_code
/- Generated from [examples/scheduler/src/fdsched.c]. -/
section code
  def file_0 : String := "include/assume.h"
  def file_1 : String := "include/refinedc_malloc.h"
  def file_2 : String := "examples/scheduler/include/fdsched/scheduler.h"
  def file_3 : String := "examples/scheduler/include/fdsched/priority.h"
  def file_4 : String := "examples/scheduler/include/fdsched/message.h"
  def file_5 : String := "examples/scheduler/src/fdsched.c"
  def loc_2 : location_info := LocationInfo file_4 218 2 218 29
  def loc_3 : location_info := LocationInfo file_4 219 2 219 17
  def loc_4 : location_info := LocationInfo file_4 220 2 220 23
  def loc_5 : location_info := LocationInfo file_4 220 2 220 9
  def loc_6 : location_info := LocationInfo file_4 220 2 220 3
  def loc_7 : location_info := LocationInfo file_4 220 2 220 3
  def loc_8 : location_info := LocationInfo file_4 220 12 220 22
  def loc_9 : location_info := LocationInfo file_4 220 13 220 22
  def loc_10 : location_info := LocationInfo file_4 220 13 220 16
  def loc_11 : location_info := LocationInfo file_4 220 13 220 16
  def loc_12 : location_info := LocationInfo file_4 219 2 219 10
  def loc_13 : location_info := LocationInfo file_4 219 3 219 10
  def loc_14 : location_info := LocationInfo file_4 219 3 219 10
  def loc_15 : location_info := LocationInfo file_4 219 3 219 4
  def loc_16 : location_info := LocationInfo file_4 219 3 219 4
  def loc_17 : location_info := LocationInfo file_4 219 13 219 16
  def loc_18 : location_info := LocationInfo file_4 219 13 219 16
  def loc_19 : location_info := LocationInfo file_4 218 2 218 11
  def loc_20 : location_info := LocationInfo file_4 218 2 218 5
  def loc_21 : location_info := LocationInfo file_4 218 2 218 5
  def loc_22 : location_info := LocationInfo file_4 218 14 218 28
  def loc_25 : location_info := LocationInfo file_4 231 2 231 36
  def loc_26 : location_info := LocationInfo file_4 231 9 231 35
  def loc_27 : location_info := LocationInfo file_4 231 9 231 17
  def loc_28 : location_info := LocationInfo file_4 231 9 231 17
  def loc_29 : location_info := LocationInfo file_4 231 9 231 10
  def loc_30 : location_info := LocationInfo file_4 231 9 231 10
  def loc_31 : location_info := LocationInfo file_4 231 21 231 35
  def loc_34 : location_info := LocationInfo file_4 246 2 246 34
  def loc_35 : location_info := LocationInfo file_4 248 2 248 34
  def loc_36 : location_info := LocationInfo file_4 251 2 257 3
  def loc_37 : location_info := LocationInfo file_4 258 2 258 14
  def loc_38 : location_info := LocationInfo file_4 258 9 258 13
  def loc_39 : location_info := LocationInfo file_4 258 9 258 13
  def loc_40 : location_info := LocationInfo file_4 251 36 255 3
  def loc_41 : location_info := LocationInfo file_4 253 4 253 30
  def loc_42 : location_info := LocationInfo file_4 254 4 254 24
  def loc_43 : location_info := LocationInfo file_4 254 4 254 11
  def loc_44 : location_info := LocationInfo file_4 254 4 254 5
  def loc_45 : location_info := LocationInfo file_4 254 4 254 5
  def loc_46 : location_info := LocationInfo file_4 254 14 254 23
  def loc_47 : location_info := LocationInfo file_4 254 15 254 23
  def loc_48 : location_info := LocationInfo file_4 254 15 254 16
  def loc_49 : location_info := LocationInfo file_4 254 15 254 16
  def loc_50 : location_info := LocationInfo file_4 253 4 253 12
  def loc_51 : location_info := LocationInfo file_4 253 4 253 5
  def loc_52 : location_info := LocationInfo file_4 253 4 253 5
  def loc_53 : location_info := LocationInfo file_4 253 15 253 29
  def loc_54 : location_info := LocationInfo file_4 255 9 257 3
  def loc_55 : location_info := LocationInfo file_4 256 4 256 26
  def loc_56 : location_info := LocationInfo file_4 256 4 256 12
  def loc_57 : location_info := LocationInfo file_4 256 4 256 5
  def loc_58 : location_info := LocationInfo file_4 256 4 256 5
  def loc_59 : location_info := LocationInfo file_4 256 15 256 25
  def loc_60 : location_info := LocationInfo file_4 256 15 256 25
  def loc_61 : location_info := LocationInfo file_4 256 15 256 19
  def loc_62 : location_info := LocationInfo file_4 256 15 256 19
  def loc_63 : location_info := LocationInfo file_4 251 6 251 34
  def loc_64 : location_info := LocationInfo file_4 251 6 251 16
  def loc_65 : location_info := LocationInfo file_4 251 6 251 16
  def loc_66 : location_info := LocationInfo file_4 251 6 251 10
  def loc_67 : location_info := LocationInfo file_4 251 6 251 10
  def loc_68 : location_info := LocationInfo file_4 251 20 251 34
  def loc_69 : location_info := LocationInfo file_4 248 25 248 33
  def loc_70 : location_info := LocationInfo file_4 248 25 248 33
  def loc_71 : location_info := LocationInfo file_4 248 25 248 26
  def loc_72 : location_info := LocationInfo file_4 248 25 248 26
  def loc_75 : location_info := LocationInfo file_4 246 9 246 32
  def loc_77 : location_info := LocationInfo file_4 246 10 246 32
  def loc_78 : location_info := LocationInfo file_4 246 10 246 29
  def loc_79 : location_info := LocationInfo file_4 246 10 246 29
  def loc_80 : location_info := LocationInfo file_4 246 30 246 31
  def loc_81 : location_info := LocationInfo file_4 246 30 246 31
  def loc_84 : location_info := LocationInfo file_3 337 2 339 3
  def loc_85 : location_info := LocationInfo file_3 337 6 337 18
  def loc_86 : location_info := LocationInfo file_3 337 2 339 3
  def loc_87 : location_info := LocationInfo file_3 337 38 339 3
  def loc_88 : location_info := LocationInfo file_3 338 4 338 22
  def loc_89 : location_info := LocationInfo file_3 337 2 339 3
  def loc_91 : location_info := LocationInfo file_3 337 28 337 31
  def loc_94 : location_info := LocationInfo file_3 337 28 337 31
  def loc_95 : location_info := LocationInfo file_3 337 35 337 36
  def loc_96 : location_info := LocationInfo file_3 338 4 338 17
  def loc_97 : location_info := LocationInfo file_3 338 4 338 17
  def loc_98 : location_info := LocationInfo file_3 338 4 338 12
  def loc_99 : location_info := LocationInfo file_3 338 4 338 12
  def loc_100 : location_info := LocationInfo file_3 338 4 338 6
  def loc_101 : location_info := LocationInfo file_3 338 4 338 6
  def loc_102 : location_info := LocationInfo file_3 338 13 338 16
  def loc_103 : location_info := LocationInfo file_3 338 13 338 16
  def loc_104 : location_info := LocationInfo file_3 338 20 338 21
  def loc_105 : location_info := LocationInfo file_3 337 19 337 26
  def loc_106 : location_info := LocationInfo file_3 337 19 337 22
  def loc_107 : location_info := LocationInfo file_3 337 19 337 22
  def loc_108 : location_info := LocationInfo file_3 337 25 337 26
  def loc_109 : location_info := LocationInfo file_3 337 16 337 17
  def loc_114 : location_info := LocationInfo file_3 358 2 358 18
  def loc_115 : location_info := LocationInfo file_3 365 2 372 3
  def loc_116 : location_info := LocationInfo file_3 365 7 365 17
  def loc_117 : location_info := LocationInfo file_3 365 2 372 3
  def loc_118 : location_info := LocationInfo file_3 373 2 373 12
  def loc_119 : location_info := LocationInfo file_3 373 9 373 11
  def loc_120 : location_info := LocationInfo file_3 373 10 373 11
  def loc_121 : location_info := LocationInfo file_3 365 30 372 3
  def loc_122 : location_info := LocationInfo file_3 366 4 366 49
  def loc_123 : location_info := LocationInfo file_3 367 4 371 5
  def loc_124 : location_info := LocationInfo file_3 365 2 372 3
  def loc_126 : location_info := LocationInfo file_3 365 25 365 26
  def loc_127 : location_info := LocationInfo file_3 367 19 369 5
  def loc_128 : location_info := LocationInfo file_3 368 6 368 32
  def loc_129 : location_info := LocationInfo file_3 368 13 368 31
  def loc_130 : location_info := LocationInfo file_3 368 13 368 22
  def loc_131 : location_info := LocationInfo file_3 368 13 368 22
  def loc_132 : location_info := LocationInfo file_3 368 25 368 31
  def loc_133 : location_info := LocationInfo file_3 368 25 368 31
  def loc_134 : location_info := LocationInfo file_3 369 11 371 5
  def loc_135 : location_info := LocationInfo file_3 370 6 370 19
  def loc_136 : location_info := LocationInfo file_3 370 6 370 12
  def loc_137 : location_info := LocationInfo file_3 370 6 370 19
  def loc_138 : location_info := LocationInfo file_3 370 6 370 19
  def loc_139 : location_info := LocationInfo file_3 370 6 370 12
  def loc_140 : location_info := LocationInfo file_3 370 16 370 18
  def loc_141 : location_info := LocationInfo file_3 367 8 367 17
  def loc_142 : location_info := LocationInfo file_3 367 8 367 17
  def loc_143 : location_info := LocationInfo file_3 366 20 366 48
  def loc_144 : location_info := LocationInfo file_3 366 20 366 35
  def loc_145 : location_info := LocationInfo file_3 366 20 366 35
  def loc_146 : location_info := LocationInfo file_3 366 36 366 47
  def loc_147 : location_info := LocationInfo file_3 366 36 366 47
  def loc_148 : location_info := LocationInfo file_3 366 36 366 47
  def loc_149 : location_info := LocationInfo file_3 366 36 366 44
  def loc_150 : location_info := LocationInfo file_3 366 36 366 44
  def loc_151 : location_info := LocationInfo file_3 366 36 366 38
  def loc_152 : location_info := LocationInfo file_3 366 36 366 38
  def loc_153 : location_info := LocationInfo file_3 366 45 366 46
  def loc_154 : location_info := LocationInfo file_3 366 45 366 46
  def loc_157 : location_info := LocationInfo file_3 365 18 365 23
  def loc_158 : location_info := LocationInfo file_3 365 18 365 19
  def loc_159 : location_info := LocationInfo file_3 365 18 365 19
  def loc_160 : location_info := LocationInfo file_3 365 22 365 23
  def loc_161 : location_info := LocationInfo file_3 365 15 365 16
  def loc_164 : location_info := LocationInfo file_3 358 15 358 17
  def loc_165 : location_info := LocationInfo file_3 358 16 358 17
  def loc_170 : location_info := LocationInfo file_3 382 2 382 20
  def loc_171 : location_info := LocationInfo file_3 382 9 382 19
  def loc_172 : location_info := LocationInfo file_3 382 9 382 15
  def loc_173 : location_info := LocationInfo file_3 382 9 382 15
  def loc_174 : location_info := LocationInfo file_3 382 18 382 19
  def loc_177 : location_info := LocationInfo file_3 395 2 395 27
  def loc_178 : location_info := LocationInfo file_3 396 2 396 26
  def loc_179 : location_info := LocationInfo file_3 397 2 397 44
  def loc_180 : location_info := LocationInfo file_3 397 2 397 16
  def loc_181 : location_info := LocationInfo file_3 397 2 397 16
  def loc_182 : location_info := LocationInfo file_3 397 2 397 10
  def loc_183 : location_info := LocationInfo file_3 397 2 397 10
  def loc_184 : location_info := LocationInfo file_3 397 2 397 4
  def loc_185 : location_info := LocationInfo file_3 397 2 397 4
  def loc_186 : location_info := LocationInfo file_3 397 11 397 15
  def loc_187 : location_info := LocationInfo file_3 397 11 397 15
  def loc_188 : location_info := LocationInfo file_3 397 2 397 44
  def loc_189 : location_info := LocationInfo file_3 397 2 397 44
  def loc_190 : location_info := LocationInfo file_3 397 2 397 16
  def loc_191 : location_info := LocationInfo file_3 397 2 397 16
  def loc_192 : location_info := LocationInfo file_3 397 2 397 10
  def loc_193 : location_info := LocationInfo file_3 397 2 397 10
  def loc_194 : location_info := LocationInfo file_3 397 2 397 4
  def loc_195 : location_info := LocationInfo file_3 397 2 397 4
  def loc_196 : location_info := LocationInfo file_3 397 11 397 15
  def loc_197 : location_info := LocationInfo file_3 397 11 397 15
  def loc_198 : location_info := LocationInfo file_3 397 20 397 43
  def loc_199 : location_info := LocationInfo file_3 397 21 397 35
  def loc_200 : location_info := LocationInfo file_3 397 33 397 34
  def loc_201 : location_info := LocationInfo file_3 397 39 397 42
  def loc_202 : location_info := LocationInfo file_3 397 39 397 42
  def loc_203 : location_info := LocationInfo file_3 396 16 396 25
  def loc_204 : location_info := LocationInfo file_3 396 16 396 20
  def loc_205 : location_info := LocationInfo file_3 396 16 396 20
  def loc_206 : location_info := LocationInfo file_3 396 23 396 25
  def loc_209 : location_info := LocationInfo file_3 395 17 395 26
  def loc_210 : location_info := LocationInfo file_3 395 17 395 21
  def loc_211 : location_info := LocationInfo file_3 395 17 395 21
  def loc_212 : location_info := LocationInfo file_3 395 24 395 26
  def loc_217 : location_info := LocationInfo file_3 410 2 410 27
  def loc_218 : location_info := LocationInfo file_3 411 2 411 26
  def loc_219 : location_info := LocationInfo file_3 412 2 412 45
  def loc_220 : location_info := LocationInfo file_3 412 2 412 16
  def loc_221 : location_info := LocationInfo file_3 412 2 412 16
  def loc_222 : location_info := LocationInfo file_3 412 2 412 10
  def loc_223 : location_info := LocationInfo file_3 412 2 412 10
  def loc_224 : location_info := LocationInfo file_3 412 2 412 4
  def loc_225 : location_info := LocationInfo file_3 412 2 412 4
  def loc_226 : location_info := LocationInfo file_3 412 11 412 15
  def loc_227 : location_info := LocationInfo file_3 412 11 412 15
  def loc_228 : location_info := LocationInfo file_3 412 2 412 45
  def loc_229 : location_info := LocationInfo file_3 412 2 412 45
  def loc_230 : location_info := LocationInfo file_3 412 2 412 16
  def loc_231 : location_info := LocationInfo file_3 412 2 412 16
  def loc_232 : location_info := LocationInfo file_3 412 2 412 10
  def loc_233 : location_info := LocationInfo file_3 412 2 412 10
  def loc_234 : location_info := LocationInfo file_3 412 2 412 4
  def loc_235 : location_info := LocationInfo file_3 412 2 412 4
  def loc_236 : location_info := LocationInfo file_3 412 11 412 15
  def loc_237 : location_info := LocationInfo file_3 412 11 412 15
  def loc_238 : location_info := LocationInfo file_3 412 20 412 44
  def loc_239 : location_info := LocationInfo file_3 412 21 412 44
  def loc_240 : location_info := LocationInfo file_3 412 22 412 36
  def loc_241 : location_info := LocationInfo file_3 412 34 412 35
  def loc_242 : location_info := LocationInfo file_3 412 40 412 43
  def loc_243 : location_info := LocationInfo file_3 412 40 412 43
  def loc_244 : location_info := LocationInfo file_3 411 16 411 25
  def loc_245 : location_info := LocationInfo file_3 411 16 411 20
  def loc_246 : location_info := LocationInfo file_3 411 16 411 20
  def loc_247 : location_info := LocationInfo file_3 411 23 411 25
  def loc_250 : location_info := LocationInfo file_3 410 17 410 26
  def loc_251 : location_info := LocationInfo file_3 410 17 410 21
  def loc_252 : location_info := LocationInfo file_3 410 17 410 21
  def loc_253 : location_info := LocationInfo file_3 410 24 410 26
  def loc_258 : location_info := LocationInfo file_2 477 2 477 41
  def loc_259 : location_info := LocationInfo file_2 479 2 479 57
  def loc_260 : location_info := LocationInfo file_2 481 2 481 52
  def loc_261 : location_info := LocationInfo file_2 483 2 483 52
  def loc_262 : location_info := LocationInfo file_2 483 2 483 20
  def loc_263 : location_info := LocationInfo file_2 483 2 483 20
  def loc_264 : location_info := LocationInfo file_2 483 21 483 40
  def loc_265 : location_info := LocationInfo file_2 483 22 483 40
  def loc_266 : location_info := LocationInfo file_2 483 22 483 27
  def loc_267 : location_info := LocationInfo file_2 483 22 483 27
  def loc_268 : location_info := LocationInfo file_2 483 42 483 50
  def loc_269 : location_info := LocationInfo file_2 483 42 483 50
  def loc_270 : location_info := LocationInfo file_2 481 2 481 19
  def loc_271 : location_info := LocationInfo file_2 481 2 481 19
  def loc_272 : location_info := LocationInfo file_2 481 20 481 45
  def loc_273 : location_info := LocationInfo file_2 481 21 481 45
  def loc_274 : location_info := LocationInfo file_2 481 21 481 45
  def loc_275 : location_info := LocationInfo file_2 481 21 481 35
  def loc_276 : location_info := LocationInfo file_2 481 21 481 35
  def loc_277 : location_info := LocationInfo file_2 481 21 481 26
  def loc_278 : location_info := LocationInfo file_2 481 21 481 26
  def loc_279 : location_info := LocationInfo file_2 481 36 481 44
  def loc_280 : location_info := LocationInfo file_2 481 36 481 44
  def loc_281 : location_info := LocationInfo file_2 481 47 481 50
  def loc_282 : location_info := LocationInfo file_2 481 47 481 50
  def loc_283 : location_info := LocationInfo file_2 479 24 479 56
  def loc_284 : location_info := LocationInfo file_2 479 24 479 56
  def loc_285 : location_info := LocationInfo file_2 479 24 479 51
  def loc_286 : location_info := LocationInfo file_2 479 24 479 51
  def loc_287 : location_info := LocationInfo file_2 479 24 479 40
  def loc_288 : location_info := LocationInfo file_2 479 24 479 40
  def loc_289 : location_info := LocationInfo file_2 479 24 479 29
  def loc_290 : location_info := LocationInfo file_2 479 24 479 29
  def loc_291 : location_info := LocationInfo file_2 479 41 479 50
  def loc_292 : location_info := LocationInfo file_2 479 41 479 50
  def loc_293 : location_info := LocationInfo file_2 479 41 479 44
  def loc_294 : location_info := LocationInfo file_2 479 41 479 44
  def loc_297 : location_info := LocationInfo file_2 477 2 477 11
  def loc_298 : location_info := LocationInfo file_2 477 2 477 5
  def loc_299 : location_info := LocationInfo file_2 477 2 477 5
  def loc_300 : location_info := LocationInfo file_2 477 14 477 40
  def loc_301 : location_info := LocationInfo file_2 477 14 477 35
  def loc_302 : location_info := LocationInfo file_2 477 14 477 35
  def loc_303 : location_info := LocationInfo file_2 477 36 477 39
  def loc_304 : location_info := LocationInfo file_2 477 36 477 39
  def loc_307 : location_info := LocationInfo file_2 501 2 501 63
  def loc_308 : location_info := LocationInfo file_2 502 2 515 3
  def loc_309 : location_info := LocationInfo file_2 503 4 503 26
  def loc_310 : location_info := LocationInfo file_2 503 11 503 25
  def loc_311 : location_info := LocationInfo file_2 504 7 515 3
  def loc_312 : location_info := LocationInfo file_2 506 4 506 74
  def loc_313 : location_info := LocationInfo file_2 509 4 512 5
  def loc_314 : location_info := LocationInfo file_2 514 4 514 15
  def loc_315 : location_info := LocationInfo file_2 514 11 514 14
  def loc_316 : location_info := LocationInfo file_2 514 11 514 14
  def loc_317 : location_info := LocationInfo file_2 509 56 512 5
  def loc_318 : location_info := LocationInfo file_2 511 6 511 58
  def loc_319 : location_info := LocationInfo file_2 511 6 511 26
  def loc_320 : location_info := LocationInfo file_2 511 6 511 26
  def loc_321 : location_info := LocationInfo file_2 511 27 511 46
  def loc_322 : location_info := LocationInfo file_2 511 28 511 46
  def loc_323 : location_info := LocationInfo file_2 511 28 511 33
  def loc_324 : location_info := LocationInfo file_2 511 28 511 33
  def loc_325 : location_info := LocationInfo file_2 511 48 511 56
  def loc_326 : location_info := LocationInfo file_2 511 48 511 56
  def loc_327 : location_info := LocationInfo file_2 509 4 512 5
  def loc_328 : location_info := LocationInfo file_2 509 8 509 54
  def loc_329 : location_info := LocationInfo file_2 509 8 509 27
  def loc_330 : location_info := LocationInfo file_2 509 8 509 27
  def loc_331 : location_info := LocationInfo file_2 509 28 509 53
  def loc_332 : location_info := LocationInfo file_2 509 29 509 53
  def loc_333 : location_info := LocationInfo file_2 509 29 509 53
  def loc_334 : location_info := LocationInfo file_2 509 29 509 43
  def loc_335 : location_info := LocationInfo file_2 509 29 509 43
  def loc_336 : location_info := LocationInfo file_2 509 29 509 34
  def loc_337 : location_info := LocationInfo file_2 509 29 509 34
  def loc_338 : location_info := LocationInfo file_2 509 44 509 52
  def loc_339 : location_info := LocationInfo file_2 509 44 509 52
  def loc_340 : location_info := LocationInfo file_2 506 26 506 73
  def loc_341 : location_info := LocationInfo file_2 506 26 506 46
  def loc_342 : location_info := LocationInfo file_2 506 26 506 46
  def loc_343 : location_info := LocationInfo file_2 506 47 506 72
  def loc_344 : location_info := LocationInfo file_2 506 48 506 72
  def loc_345 : location_info := LocationInfo file_2 506 48 506 72
  def loc_346 : location_info := LocationInfo file_2 506 48 506 62
  def loc_347 : location_info := LocationInfo file_2 506 48 506 62
  def loc_348 : location_info := LocationInfo file_2 506 48 506 53
  def loc_349 : location_info := LocationInfo file_2 506 48 506 53
  def loc_350 : location_info := LocationInfo file_2 506 63 506 71
  def loc_351 : location_info := LocationInfo file_2 506 63 506 71
  def loc_354 : location_info := LocationInfo file_2 502 6 502 42
  def loc_355 : location_info := LocationInfo file_2 502 6 502 32
  def loc_356 : location_info := LocationInfo file_2 502 6 502 32
  def loc_357 : location_info := LocationInfo file_2 502 33 502 41
  def loc_358 : location_info := LocationInfo file_2 502 33 502 41
  def loc_359 : location_info := LocationInfo file_2 501 17 501 62
  def loc_360 : location_info := LocationInfo file_2 501 17 501 41
  def loc_361 : location_info := LocationInfo file_2 501 17 501 41
  def loc_362 : location_info := LocationInfo file_2 501 42 501 61
  def loc_363 : location_info := LocationInfo file_2 501 43 501 61
  def loc_364 : location_info := LocationInfo file_2 501 43 501 48
  def loc_365 : location_info := LocationInfo file_2 501 43 501 48
  def loc_370 : location_info := LocationInfo file_2 520 2 520 44
  def loc_371 : location_info := LocationInfo file_2 520 9 520 43
  def loc_372 : location_info := LocationInfo file_2 520 9 520 38
  def loc_373 : location_info := LocationInfo file_2 520 9 520 38
  def loc_374 : location_info := LocationInfo file_2 520 9 520 38
  def loc_375 : location_info := LocationInfo file_2 520 9 520 36
  def loc_376 : location_info := LocationInfo file_2 520 9 520 36
  def loc_377 : location_info := LocationInfo file_2 520 9 520 25
  def loc_378 : location_info := LocationInfo file_2 520 9 520 25
  def loc_379 : location_info := LocationInfo file_2 520 9 520 14
  def loc_380 : location_info := LocationInfo file_2 520 9 520 14
  def loc_381 : location_info := LocationInfo file_2 520 26 520 35
  def loc_382 : location_info := LocationInfo file_2 520 26 520 35
  def loc_383 : location_info := LocationInfo file_2 520 26 520 29
  def loc_384 : location_info := LocationInfo file_2 520 26 520 29
  def loc_385 : location_info := LocationInfo file_2 520 39 520 42
  def loc_386 : location_info := LocationInfo file_2 520 39 520 42
  def loc_389 : location_info := LocationInfo file_5 693 2 693 24
  def loc_390 : location_info := LocationInfo file_5 696 2 696 43
  def loc_391 : location_info := LocationInfo file_5 708 2 710 3
  def loc_392 : location_info := LocationInfo file_5 708 6 708 18
  def loc_393 : location_info := LocationInfo file_5 708 2 710 3
  def loc_394 : location_info := LocationInfo file_5 721 2 724 3
  def loc_395 : location_info := LocationInfo file_5 721 6 721 19
  def loc_396 : location_info := LocationInfo file_5 721 2 724 3
  def loc_397 : location_info := LocationInfo file_5 721 65 724 3
  def loc_398 : location_info := LocationInfo file_5 722 4 722 87
  def loc_399 : location_info := LocationInfo file_5 723 4 723 68
  def loc_400 : location_info := LocationInfo file_5 721 2 724 3
  def loc_402 : location_info := LocationInfo file_5 721 54 721 58
  def loc_405 : location_info := LocationInfo file_5 721 54 721 58
  def loc_406 : location_info := LocationInfo file_5 721 62 721 63
  def loc_407 : location_info := LocationInfo file_5 723 4 723 33
  def loc_408 : location_info := LocationInfo file_5 723 4 723 28
  def loc_409 : location_info := LocationInfo file_5 723 4 723 28
  def loc_410 : location_info := LocationInfo file_5 723 4 723 22
  def loc_411 : location_info := LocationInfo file_5 723 4 723 22
  def loc_412 : location_info := LocationInfo file_5 723 4 723 14
  def loc_413 : location_info := LocationInfo file_5 723 4 723 7
  def loc_414 : location_info := LocationInfo file_5 723 4 723 7
  def loc_415 : location_info := LocationInfo file_5 723 23 723 27
  def loc_416 : location_info := LocationInfo file_5 723 23 723 27
  def loc_417 : location_info := LocationInfo file_5 723 36 723 67
  def loc_418 : location_info := LocationInfo file_5 723 37 723 67
  def loc_419 : location_info := LocationInfo file_5 723 37 723 61
  def loc_420 : location_info := LocationInfo file_5 723 37 723 61
  def loc_421 : location_info := LocationInfo file_5 723 37 723 55
  def loc_422 : location_info := LocationInfo file_5 723 37 723 55
  def loc_423 : location_info := LocationInfo file_5 723 37 723 47
  def loc_424 : location_info := LocationInfo file_5 723 37 723 40
  def loc_425 : location_info := LocationInfo file_5 723 37 723 40
  def loc_426 : location_info := LocationInfo file_5 723 56 723 60
  def loc_427 : location_info := LocationInfo file_5 723 56 723 60
  def loc_428 : location_info := LocationInfo file_5 722 4 722 28
  def loc_429 : location_info := LocationInfo file_5 722 4 722 28
  def loc_430 : location_info := LocationInfo file_5 722 4 722 22
  def loc_431 : location_info := LocationInfo file_5 722 4 722 22
  def loc_432 : location_info := LocationInfo file_5 722 4 722 14
  def loc_433 : location_info := LocationInfo file_5 722 4 722 7
  def loc_434 : location_info := LocationInfo file_5 722 4 722 7
  def loc_435 : location_info := LocationInfo file_5 722 23 722 27
  def loc_436 : location_info := LocationInfo file_5 722 23 722 27
  def loc_437 : location_info := LocationInfo file_5 722 31 722 86
  def loc_438 : location_info := LocationInfo file_5 722 31 722 86
  def loc_440 : location_info := LocationInfo file_5 722 55 722 69
  def loc_441 : location_info := LocationInfo file_5 722 71 722 85
  def loc_442 : location_info := LocationInfo file_5 721 20 721 52
  def loc_443 : location_info := LocationInfo file_5 721 20 721 24
  def loc_444 : location_info := LocationInfo file_5 721 20 721 24
  def loc_445 : location_info := LocationInfo file_5 721 27 721 52
  def loc_446 : location_info := LocationInfo file_5 721 28 721 47
  def loc_447 : location_info := LocationInfo file_5 721 50 721 51
  def loc_448 : location_info := LocationInfo file_5 721 17 721 18
  def loc_451 : location_info := LocationInfo file_5 708 62 710 3
  def loc_452 : location_info := LocationInfo file_5 709 4 709 68
  def loc_453 : location_info := LocationInfo file_5 708 2 710 3
  def loc_455 : location_info := LocationInfo file_5 708 52 708 55
  def loc_458 : location_info := LocationInfo file_5 708 52 708 55
  def loc_459 : location_info := LocationInfo file_5 708 59 708 60
  def loc_460 : location_info := LocationInfo file_5 709 4 709 29
  def loc_461 : location_info := LocationInfo file_5 709 4 709 29
  def loc_462 : location_info := LocationInfo file_5 709 4 709 24
  def loc_463 : location_info := LocationInfo file_5 709 4 709 24
  def loc_464 : location_info := LocationInfo file_5 709 4 709 14
  def loc_465 : location_info := LocationInfo file_5 709 4 709 7
  def loc_466 : location_info := LocationInfo file_5 709 4 709 7
  def loc_467 : location_info := LocationInfo file_5 709 25 709 28
  def loc_468 : location_info := LocationInfo file_5 709 25 709 28
  def loc_469 : location_info := LocationInfo file_5 709 32 709 67
  def loc_470 : location_info := LocationInfo file_5 709 32 709 67
  def loc_472 : location_info := LocationInfo file_5 709 51 709 52
  def loc_473 : location_info := LocationInfo file_5 709 54 709 66
  def loc_474 : location_info := LocationInfo file_5 708 19 708 50
  def loc_475 : location_info := LocationInfo file_5 708 19 708 22
  def loc_476 : location_info := LocationInfo file_5 708 19 708 22
  def loc_477 : location_info := LocationInfo file_5 708 25 708 50
  def loc_478 : location_info := LocationInfo file_5 708 26 708 45
  def loc_479 : location_info := LocationInfo file_5 708 48 708 49
  def loc_480 : location_info := LocationInfo file_5 708 16 708 17
  def loc_483 : location_info := LocationInfo file_5 696 2 696 17
  def loc_484 : location_info := LocationInfo file_5 696 2 696 17
  def loc_485 : location_info := LocationInfo file_5 696 18 696 41
  def loc_486 : location_info := LocationInfo file_5 696 19 696 41
  def loc_487 : location_info := LocationInfo file_5 696 19 696 29
  def loc_488 : location_info := LocationInfo file_5 696 19 696 22
  def loc_489 : location_info := LocationInfo file_5 696 19 696 22
  def loc_490 : location_info := LocationInfo file_5 693 2 693 19
  def loc_491 : location_info := LocationInfo file_5 693 2 693 5
  def loc_492 : location_info := LocationInfo file_5 693 2 693 5
  def loc_493 : location_info := LocationInfo file_5 693 22 693 23
  def loc_496 : location_info := LocationInfo file_5 736 2 736 33
  def loc_497 : location_info := LocationInfo file_5 739 2 739 32
  def loc_498 : location_info := LocationInfo file_5 740 2 741 15
  def loc_499 : location_info := LocationInfo file_5 743 2 743 46
  def loc_500 : location_info := LocationInfo file_5 744 2 744 22
  def loc_501 : location_info := LocationInfo file_5 746 2 746 11
  def loc_502 : location_info := LocationInfo file_5 746 9 746 10
  def loc_503 : location_info := LocationInfo file_5 744 2 744 19
  def loc_504 : location_info := LocationInfo file_5 744 2 744 5
  def loc_505 : location_info := LocationInfo file_5 744 2 744 5
  def loc_506 : location_info := LocationInfo file_5 743 2 743 40
  def loc_507 : location_info := LocationInfo file_5 743 2 743 40
  def loc_508 : location_info := LocationInfo file_5 743 2 743 21
  def loc_509 : location_info := LocationInfo file_5 743 2 743 21
  def loc_510 : location_info := LocationInfo file_5 743 2 743 5
  def loc_511 : location_info := LocationInfo file_5 743 2 743 5
  def loc_512 : location_info := LocationInfo file_5 743 22 743 39
  def loc_513 : location_info := LocationInfo file_5 743 22 743 39
  def loc_514 : location_info := LocationInfo file_5 743 22 743 25
  def loc_515 : location_info := LocationInfo file_5 743 22 743 25
  def loc_516 : location_info := LocationInfo file_5 743 43 743 45
  def loc_517 : location_info := LocationInfo file_5 743 43 743 45
  def loc_518 : location_info := LocationInfo file_5 741 4 741 15
  def loc_519 : location_info := LocationInfo file_5 741 11 741 14
  def loc_520 : location_info := LocationInfo file_5 741 11 741 14
  def loc_521 : location_info := LocationInfo file_5 740 2 741 15
  def loc_522 : location_info := LocationInfo file_5 740 6 740 9
  def loc_523 : location_info := LocationInfo file_5 740 6 740 9
  def loc_524 : location_info := LocationInfo file_5 739 12 739 31
  def loc_525 : location_info := LocationInfo file_5 739 12 739 17
  def loc_526 : location_info := LocationInfo file_5 739 12 739 17
  def loc_527 : location_info := LocationInfo file_5 739 18 739 20
  def loc_528 : location_info := LocationInfo file_5 739 18 739 20
  def loc_529 : location_info := LocationInfo file_5 739 22 739 23
  def loc_530 : location_info := LocationInfo file_5 739 25 739 30
  def loc_533 : location_info := LocationInfo file_5 736 9 736 31
  def loc_534 : location_info := LocationInfo file_5 736 9 736 26
  def loc_535 : location_info := LocationInfo file_5 736 9 736 26
  def loc_536 : location_info := LocationInfo file_5 736 9 736 12
  def loc_537 : location_info := LocationInfo file_5 736 9 736 12
  def loc_538 : location_info := LocationInfo file_5 736 29 736 31
  def loc_541 : location_info := LocationInfo file_5 761 2 761 59
  def loc_542 : location_info := LocationInfo file_5 761 2 761 28
  def loc_543 : location_info := LocationInfo file_5 761 2 761 28
  def loc_544 : location_info := LocationInfo file_5 761 2 761 22
  def loc_545 : location_info := LocationInfo file_5 761 2 761 22
  def loc_546 : location_info := LocationInfo file_5 761 2 761 12
  def loc_547 : location_info := LocationInfo file_5 761 2 761 5
  def loc_548 : location_info := LocationInfo file_5 761 2 761 5
  def loc_549 : location_info := LocationInfo file_5 761 23 761 27
  def loc_550 : location_info := LocationInfo file_5 761 23 761 27
  def loc_551 : location_info := LocationInfo file_5 761 31 761 58
  def loc_552 : location_info := LocationInfo file_5 761 31 761 58
  def loc_554 : location_info := LocationInfo file_5 761 50 761 54
  def loc_555 : location_info := LocationInfo file_5 761 50 761 54
  def loc_556 : location_info := LocationInfo file_5 761 56 761 57
  def loc_557 : location_info := LocationInfo file_5 761 56 761 57
  def loc_560 : location_info := LocationInfo file_5 945 2 945 10
  def loc_561 : location_info := LocationInfo file_5 947 2 947 32
  def loc_562 : location_info := LocationInfo file_5 949 2 971 3
  def loc_563 : location_info := LocationInfo file_5 949 12 971 3
  def loc_564 : location_info := LocationInfo file_5 950 4 970 19
  def loc_566 : location_info := LocationInfo file_5 950 7 970 5
  def loc_567 : location_info := LocationInfo file_5 952 6 952 44
  def loc_568 : location_info := LocationInfo file_5 955 6 955 54
  def loc_569 : location_info := LocationInfo file_5 958 6 959 14
  def loc_570 : location_info := LocationInfo file_5 962 6 962 44
  def loc_571 : location_info := LocationInfo file_5 965 6 965 16
  def loc_572 : location_info := LocationInfo file_5 968 6 969 19
  def loc_573 : location_info := LocationInfo file_5 969 8 969 19
  def loc_574 : location_info := LocationInfo file_5 969 15 969 18
  def loc_575 : location_info := LocationInfo file_5 969 15 969 18
  def loc_576 : location_info := LocationInfo file_5 968 6 969 19
  def loc_577 : location_info := LocationInfo file_5 968 10 968 13
  def loc_578 : location_info := LocationInfo file_5 968 10 968 13
  def loc_579 : location_info := LocationInfo file_5 965 6 965 10
  def loc_580 : location_info := LocationInfo file_5 965 6 965 10
  def loc_581 : location_info := LocationInfo file_5 965 11 965 14
  def loc_582 : location_info := LocationInfo file_5 965 11 965 14
  def loc_583 : location_info := LocationInfo file_5 962 6 962 9
  def loc_584 : location_info := LocationInfo file_5 962 12 962 43
  def loc_585 : location_info := LocationInfo file_5 962 12 962 25
  def loc_586 : location_info := LocationInfo file_5 962 12 962 25
  def loc_587 : location_info := LocationInfo file_5 962 26 962 37
  def loc_588 : location_info := LocationInfo file_5 962 27 962 37
  def loc_589 : location_info := LocationInfo file_5 962 27 962 30
  def loc_590 : location_info := LocationInfo file_5 962 27 962 30
  def loc_591 : location_info := LocationInfo file_5 962 39 962 42
  def loc_592 : location_info := LocationInfo file_5 962 39 962 42
  def loc_593 : location_info := LocationInfo file_5 959 8 959 14
  def loc_594 : location_info := LocationInfo file_5 958 6 959 14
  def loc_595 : location_info := LocationInfo file_5 958 10 958 14
  def loc_597 : location_info := LocationInfo file_5 958 11 958 14
  def loc_598 : location_info := LocationInfo file_5 958 11 958 14
  def loc_599 : location_info := LocationInfo file_5 955 28 955 53
  def loc_600 : location_info := LocationInfo file_5 955 28 955 40
  def loc_601 : location_info := LocationInfo file_5 955 28 955 40
  def loc_602 : location_info := LocationInfo file_5 955 41 955 52
  def loc_603 : location_info := LocationInfo file_5 955 42 955 52
  def loc_604 : location_info := LocationInfo file_5 955 42 955 45
  def loc_605 : location_info := LocationInfo file_5 955 42 955 45
  def loc_608 : location_info := LocationInfo file_5 952 6 952 9
  def loc_609 : location_info := LocationInfo file_5 952 12 952 43
  def loc_610 : location_info := LocationInfo file_5 952 12 952 38
  def loc_611 : location_info := LocationInfo file_5 952 12 952 38
  def loc_612 : location_info := LocationInfo file_5 952 39 952 42
  def loc_613 : location_info := LocationInfo file_5 952 39 952 42
  def loc_614 : location_info := LocationInfo file_5 970 13 970 17
  def loc_616 : location_info := LocationInfo file_5 970 14 970 17
  def loc_617 : location_info := LocationInfo file_5 970 14 970 17
  def loc_618 : location_info := LocationInfo file_5 949 9 949 10
  def loc_619 : location_info := LocationInfo file_5 947 9 947 30
  def loc_620 : location_info := LocationInfo file_5 947 9 947 26
  def loc_621 : location_info := LocationInfo file_5 947 9 947 26
  def loc_622 : location_info := LocationInfo file_5 947 9 947 12
  def loc_623 : location_info := LocationInfo file_5 947 9 947 12
  def loc_624 : location_info := LocationInfo file_5 947 29 947 30
  def loc_627 : location_info := LocationInfo file_0 629 2 629 12
  def loc_628 : location_info := LocationInfo file_0 634 2 634 11
  def loc_629 : location_info := LocationInfo file_0 634 9 634 10
  def loc_630 : location_info := LocationInfo file_0 629 10 629 12
  def loc_631 : location_info := LocationInfo file_0 629 8 629 9
  def loc_634 : location_info := LocationInfo file_1 662 2 662 23
  def loc_635 : location_info := LocationInfo file_1 663 2 663 42
  def loc_636 : location_info := LocationInfo file_1 664 2 664 11
  def loc_637 : location_info := LocationInfo file_1 664 9 664 10
  def loc_638 : location_info := LocationInfo file_1 664 9 664 10
  def loc_639 : location_info := LocationInfo file_1 663 26 663 42
  def loc_640 : location_info := LocationInfo file_1 663 28 663 40
  def loc_641 : location_info := LocationInfo file_1 663 28 663 37
  def loc_642 : location_info := LocationInfo file_1 663 28 663 37
  def loc_643 : location_info := LocationInfo file_1 663 2 663 42
  def loc_644 : location_info := LocationInfo file_1 663 5 663 24
  def loc_645 : location_info := LocationInfo file_1 663 5 663 6
  def loc_646 : location_info := LocationInfo file_1 663 5 663 6
  def loc_647 : location_info := LocationInfo file_1 663 10 663 24
  def loc_648 : location_info := LocationInfo file_1 662 12 662 22
  def loc_649 : location_info := LocationInfo file_1 662 12 662 18
  def loc_650 : location_info := LocationInfo file_1 662 12 662 18
  def loc_651 : location_info := LocationInfo file_1 662 19 662 21
  def loc_652 : location_info := LocationInfo file_1 662 19 662 21
  def loc_657 : location_info := LocationInfo file_5 677 2 677 11
  def loc_658 : location_info := LocationInfo file_5 677 9 677 10
  def loc_661 : location_info := LocationInfo file_5 780 2 780 46
  def loc_662 : location_info := LocationInfo file_5 783 2 783 14
  def loc_663 : location_info := LocationInfo file_5 786 2 786 107
  def loc_664 : location_info := LocationInfo file_5 788 2 796 3
  def loc_665 : location_info := LocationInfo file_5 788 13 792 3
  def loc_666 : location_info := LocationInfo file_5 790 4 790 14
  def loc_667 : location_info := LocationInfo file_5 791 4 791 13
  def loc_668 : location_info := LocationInfo file_5 791 11 791 12
  def loc_669 : location_info := LocationInfo file_5 791 11 791 12
  def loc_670 : location_info := LocationInfo file_5 790 4 790 8
  def loc_671 : location_info := LocationInfo file_5 790 4 790 8
  def loc_672 : location_info := LocationInfo file_5 790 9 790 12
  def loc_673 : location_info := LocationInfo file_5 790 9 790 12
  def loc_674 : location_info := LocationInfo file_5 792 9 796 3
  def loc_675 : location_info := LocationInfo file_5 793 4 793 17
  def loc_676 : location_info := LocationInfo file_5 794 4 794 35
  def loc_677 : location_info := LocationInfo file_5 795 4 795 13
  def loc_678 : location_info := LocationInfo file_5 795 11 795 12
  def loc_679 : location_info := LocationInfo file_5 794 4 794 16
  def loc_680 : location_info := LocationInfo file_5 794 4 794 16
  def loc_681 : location_info := LocationInfo file_5 794 17 794 28
  def loc_682 : location_info := LocationInfo file_5 794 18 794 28
  def loc_683 : location_info := LocationInfo file_5 794 18 794 21
  def loc_684 : location_info := LocationInfo file_5 794 18 794 21
  def loc_685 : location_info := LocationInfo file_5 794 30 794 33
  def loc_686 : location_info := LocationInfo file_5 794 30 794 33
  def loc_687 : location_info := LocationInfo file_5 793 4 793 12
  def loc_688 : location_info := LocationInfo file_5 793 4 793 7
  def loc_689 : location_info := LocationInfo file_5 793 4 793 7
  def loc_690 : location_info := LocationInfo file_5 793 15 793 16
  def loc_691 : location_info := LocationInfo file_5 793 15 793 16
  def loc_692 : location_info := LocationInfo file_5 788 6 788 11
  def loc_693 : location_info := LocationInfo file_5 788 6 788 7
  def loc_694 : location_info := LocationInfo file_5 788 6 788 7
  def loc_695 : location_info := LocationInfo file_5 788 10 788 11
  def loc_696 : location_info := LocationInfo file_5 786 10 786 106
  def loc_697 : location_info := LocationInfo file_5 786 10 786 14
  def loc_698 : location_info := LocationInfo file_5 786 10 786 14
  def loc_699 : location_info := LocationInfo file_5 786 15 786 17
  def loc_700 : location_info := LocationInfo file_5 786 15 786 17
  def loc_701 : location_info := LocationInfo file_5 786 19 786 29
  def loc_702 : location_info := LocationInfo file_5 786 20 786 29
  def loc_703 : location_info := LocationInfo file_5 786 20 786 23
  def loc_704 : location_info := LocationInfo file_5 786 20 786 23
  def loc_705 : location_info := LocationInfo file_5 786 31 786 105
  def loc_706 : location_info := LocationInfo file_5 786 32 786 78
  def loc_707 : location_info := LocationInfo file_5 786 32 786 61
  def loc_708 : location_info := LocationInfo file_5 786 32 786 36
  def loc_709 : location_info := LocationInfo file_5 786 39 786 61
  def loc_710 : location_info := LocationInfo file_5 786 64 786 78
  def loc_711 : location_info := LocationInfo file_5 786 81 786 104
  def loc_714 : location_info := LocationInfo file_5 783 9 783 12
  def loc_715 : location_info := LocationInfo file_5 783 9 783 12
  def loc_716 : location_info := LocationInfo file_5 780 24 780 45
  def loc_717 : location_info := LocationInfo file_5 780 24 780 31
  def loc_718 : location_info := LocationInfo file_5 780 24 780 31
  def loc_719 : location_info := LocationInfo file_5 780 32 780 44
  def loc_724 : location_info := LocationInfo file_5 820 2 820 10
  def loc_725 : location_info := LocationInfo file_5 821 2 821 20
  def loc_726 : location_info := LocationInfo file_5 835 2 839 15
  def loc_727 : location_info := LocationInfo file_5 841 2 845 15
  def loc_728 : location_info := LocationInfo file_5 843 4 843 21
  def loc_729 : location_info := LocationInfo file_5 843 11 843 20
  def loc_730 : location_info := LocationInfo file_5 843 11 843 20
  def loc_731 : location_info := LocationInfo file_5 845 4 845 15
  def loc_732 : location_info := LocationInfo file_5 845 11 845 14
  def loc_733 : location_info := LocationInfo file_5 845 11 845 14
  def loc_734 : location_info := LocationInfo file_5 841 6 841 95
  def loc_735 : location_info := LocationInfo file_5 841 6 841 51
  def loc_736 : location_info := LocationInfo file_5 841 6 841 26
  def loc_737 : location_info := LocationInfo file_5 841 6 841 26
  def loc_738 : location_info := LocationInfo file_5 841 8 841 25
  def loc_739 : location_info := LocationInfo file_5 841 8 841 23
  def loc_740 : location_info := LocationInfo file_5 841 8 841 23
  def loc_741 : location_info := LocationInfo file_5 841 30 841 51
  def loc_742 : location_info := LocationInfo file_5 841 55 841 95
  def loc_743 : location_info := LocationInfo file_5 841 55 841 75
  def loc_744 : location_info := LocationInfo file_5 841 55 841 75
  def loc_745 : location_info := LocationInfo file_5 841 57 841 74
  def loc_746 : location_info := LocationInfo file_5 841 57 841 72
  def loc_747 : location_info := LocationInfo file_5 841 57 841 72
  def loc_748 : location_info := LocationInfo file_5 841 79 841 95
  def loc_750 : location_info := LocationInfo file_5 835 5 838 3
  def loc_751 : location_info := LocationInfo file_5 836 4 836 39
  def loc_752 : location_info := LocationInfo file_5 837 4 837 28
  def loc_753 : location_info := LocationInfo file_5 837 14 837 28
  def loc_754 : location_info := LocationInfo file_5 837 14 837 23
  def loc_755 : location_info := LocationInfo file_5 837 26 837 27
  def loc_756 : location_info := LocationInfo file_5 837 4 837 28
  def loc_757 : location_info := LocationInfo file_5 837 8 837 12
  def loc_759 : location_info := LocationInfo file_5 837 9 837 12
  def loc_760 : location_info := LocationInfo file_5 837 9 837 12
  def loc_761 : location_info := LocationInfo file_5 836 4 836 7
  def loc_762 : location_info := LocationInfo file_5 836 10 836 38
  def loc_763 : location_info := LocationInfo file_5 836 10 836 29
  def loc_764 : location_info := LocationInfo file_5 836 10 836 29
  def loc_765 : location_info := LocationInfo file_5 836 30 836 33
  def loc_766 : location_info := LocationInfo file_5 836 30 836 33
  def loc_767 : location_info := LocationInfo file_5 836 35 836 37
  def loc_768 : location_info := LocationInfo file_5 836 35 836 37
  def loc_769 : location_info := LocationInfo file_5 839 9 839 13
  def loc_771 : location_info := LocationInfo file_5 839 10 839 13
  def loc_772 : location_info := LocationInfo file_5 839 10 839 13
  def loc_773 : location_info := LocationInfo file_5 821 18 821 19
  def loc_778 : location_info := LocationInfo file_5 873 2 873 24
  def loc_779 : location_info := LocationInfo file_5 887 2 894 3
  def loc_780 : location_info := LocationInfo file_5 887 7 887 21
  def loc_781 : location_info := LocationInfo file_5 887 2 894 3
  def loc_782 : location_info := LocationInfo file_5 895 2 895 14
  def loc_783 : location_info := LocationInfo file_5 895 9 895 13
  def loc_784 : location_info := LocationInfo file_5 895 9 895 13
  def loc_785 : location_info := LocationInfo file_5 887 52 894 3
  def loc_786 : location_info := LocationInfo file_5 888 4 888 33
  def loc_787 : location_info := LocationInfo file_5 889 4 889 36
  def loc_788 : location_info := LocationInfo file_5 890 4 891 17
  def loc_789 : location_info := LocationInfo file_5 892 4 893 15
  def loc_790 : location_info := LocationInfo file_5 887 2 894 3
  def loc_792 : location_info := LocationInfo file_5 887 46 887 48
  def loc_793 : location_info := LocationInfo file_5 893 6 893 15
  def loc_794 : location_info := LocationInfo file_5 893 6 893 10
  def loc_795 : location_info := LocationInfo file_5 893 13 893 14
  def loc_796 : location_info := LocationInfo file_5 892 4 893 15
  def loc_797 : location_info := LocationInfo file_5 892 8 892 15
  def loc_798 : location_info := LocationInfo file_5 892 8 892 11
  def loc_799 : location_info := LocationInfo file_5 892 8 892 11
  def loc_800 : location_info := LocationInfo file_5 892 14 892 15
  def loc_801 : location_info := LocationInfo file_5 891 6 891 17
  def loc_802 : location_info := LocationInfo file_5 891 13 891 16
  def loc_803 : location_info := LocationInfo file_5 891 13 891 16
  def loc_804 : location_info := LocationInfo file_5 890 4 891 17
  def loc_805 : location_info := LocationInfo file_5 890 8 890 15
  def loc_806 : location_info := LocationInfo file_5 890 8 890 11
  def loc_807 : location_info := LocationInfo file_5 890 8 890 11
  def loc_808 : location_info := LocationInfo file_5 890 14 890 15
  def loc_809 : location_info := LocationInfo file_5 889 4 889 7
  def loc_810 : location_info := LocationInfo file_5 889 10 889 35
  def loc_811 : location_info := LocationInfo file_5 889 10 889 26
  def loc_812 : location_info := LocationInfo file_5 889 10 889 26
  def loc_813 : location_info := LocationInfo file_5 889 27 889 30
  def loc_814 : location_info := LocationInfo file_5 889 27 889 30
  def loc_815 : location_info := LocationInfo file_5 889 32 889 34
  def loc_816 : location_info := LocationInfo file_5 889 32 889 34
  def loc_817 : location_info := LocationInfo file_5 888 4 888 6
  def loc_818 : location_info := LocationInfo file_5 888 9 888 32
  def loc_819 : location_info := LocationInfo file_5 888 9 888 32
  def loc_820 : location_info := LocationInfo file_5 888 9 888 32
  def loc_821 : location_info := LocationInfo file_5 888 9 888 28
  def loc_822 : location_info := LocationInfo file_5 888 9 888 28
  def loc_823 : location_info := LocationInfo file_5 888 9 888 12
  def loc_824 : location_info := LocationInfo file_5 888 9 888 12
  def loc_825 : location_info := LocationInfo file_5 888 29 888 31
  def loc_826 : location_info := LocationInfo file_5 888 29 888 31
  def loc_827 : location_info := LocationInfo file_5 887 22 887 44
  def loc_828 : location_info := LocationInfo file_5 887 22 887 24
  def loc_829 : location_info := LocationInfo file_5 887 22 887 24
  def loc_830 : location_info := LocationInfo file_5 887 27 887 44
  def loc_831 : location_info := LocationInfo file_5 887 27 887 44
  def loc_832 : location_info := LocationInfo file_5 887 27 887 30
  def loc_833 : location_info := LocationInfo file_5 887 27 887 30
  def loc_834 : location_info := LocationInfo file_5 887 19 887 20
  def loc_837 : location_info := LocationInfo file_5 873 22 873 23
  def loc_842 : location_info := LocationInfo file_5 917 2 917 10
  def loc_843 : location_info := LocationInfo file_5 934 2 938 20
  def loc_844 : location_info := LocationInfo file_5 940 2 940 13
  def loc_845 : location_info := LocationInfo file_5 940 9 940 12
  def loc_846 : location_info := LocationInfo file_5 940 9 940 12
  def loc_848 : location_info := LocationInfo file_5 934 5 938 3
  def loc_849 : location_info := LocationInfo file_5 935 4 935 30
  def loc_850 : location_info := LocationInfo file_5 936 4 937 17
  def loc_851 : location_info := LocationInfo file_5 937 6 937 17
  def loc_852 : location_info := LocationInfo file_5 937 13 937 16
  def loc_853 : location_info := LocationInfo file_5 937 13 937 16
  def loc_854 : location_info := LocationInfo file_5 936 4 937 17
  def loc_855 : location_info := LocationInfo file_5 936 8 936 15
  def loc_856 : location_info := LocationInfo file_5 936 8 936 11
  def loc_857 : location_info := LocationInfo file_5 936 8 936 11
  def loc_858 : location_info := LocationInfo file_5 936 14 936 15
  def loc_859 : location_info := LocationInfo file_5 935 4 935 7
  def loc_860 : location_info := LocationInfo file_5 935 10 935 29
  def loc_861 : location_info := LocationInfo file_5 935 10 935 24
  def loc_862 : location_info := LocationInfo file_5 935 10 935 24
  def loc_863 : location_info := LocationInfo file_5 935 25 935 28
  def loc_864 : location_info := LocationInfo file_5 935 25 935 28
  def loc_865 : location_info := LocationInfo file_5 938 11 938 18
  def loc_866 : location_info := LocationInfo file_5 938 11 938 14
  def loc_867 : location_info := LocationInfo file_5 938 11 938 14
  def loc_868 : location_info := LocationInfo file_5 938 17 938 18

  /- Definition of struct [__cerbty_unnamed_tag_5]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_5 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [pollfd]. -/
  def struct_pollfd : struct_layout := {
    sl_members := [
      (some "fd", it_layout i32),
      (some "events", it_layout i16),
      (some "revents", it_layout i16)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [message]. -/
  def struct_message : struct_layout := {
    sl_members := [
      (some "type", it_layout u8),
      (none, Layout 7 0),
      (some "len", it_layout size_t),
      (some "next", void*),
      (some "data", mk_array_layout (it_layout u8) 4079),
      (none, Layout 1 0)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [message_queue]. -/
  def struct_message_queue : struct_layout := {
    sl_members := [
      (some "first", void*),
      (some "last", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [prio_bitmap]. -/
  def struct_prio_bitmap : struct_layout := {
    sl_members := [
      (some "bits", mk_array_layout (it_layout u64) 4)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [callback]. -/
  def struct_callback : struct_layout := {
    sl_members := [
      (some "prio", it_layout u8),
      (none, Layout 7 0),
      (some "f", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [npfp_scheduler]. -/
  def struct_npfp_scheduler : struct_layout := {
    sl_members := [
      (some "callbacks", mk_array_layout (layout_of struct_callback) 256),
      (some "pending", mk_array_layout (layout_of struct_message_queue) 256),
      (some "prio_levels", layout_of struct_prio_bitmap)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [fd_scheduler]. -/
  def struct_fd_scheduler : struct_layout := {
    sl_members := [
      (some "input_channels", mk_array_layout (it_layout i32) 16),
      (some "num_channels", it_layout u64),
      (some "sched", layout_of struct_npfp_scheduler)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [message_queue_add]. -/
  def impl_message_queue_add : function := {
    f_args := [
      ("q", void*),
      ("msg", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_19 ((LocInfoE loc_20 (!{PtrOp} (LocInfoE loc_21 ("msg")))) at{struct_message} "next") <-{ PtrOp }
          LocInfoE loc_22 (NULL) ;
        locinfo: loc_3 ;
        LocInfoE loc_13 (!{PtrOp} (LocInfoE loc_14 ((LocInfoE loc_15 (!{PtrOp} (LocInfoE loc_16 ("q")))) at{struct_message_queue} "last"))) <-{ PtrOp }
          LocInfoE loc_17 (use{PtrOp} (LocInfoE loc_18 ("msg"))) ;
        locinfo: loc_4 ;
        LocInfoE loc_5 ((LocInfoE loc_6 (!{PtrOp} (LocInfoE loc_7 ("q")))) at{struct_message_queue} "last") <-{ PtrOp }
          LocInfoE loc_8 (&(LocInfoE loc_9 ((LocInfoE loc_10 (!{PtrOp} (LocInfoE loc_11 ("msg")))) at{struct_message} "next"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [message_queue_empty]. -/
  def impl_message_queue_empty : function := {
    f_args := [
      ("q", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_25 ;
        Return (LocInfoE loc_26 ((LocInfoE loc_27 (use{PtrOp} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("q")))) at{struct_message_queue} "first")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_31 (NULL))))
      ]> ∅
    )
  }

  /- Definition of function [message_queue_remove]. -/
  def impl_message_queue_remove (global_message_queue_empty : loc): function := {
    f_args := [
      ("q", void*)
    ],
    f_local_vars := [
      ("head", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_34 ;
        assert{IntOp i32}: (LocInfoE loc_75 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_77 (Call (LocInfoE loc_79 (global_message_queue_empty)) [ LocInfoE loc_80 (use{PtrOp} (LocInfoE loc_81 ("q"))) ])))) ;
        "head" <-{ PtrOp }
          LocInfoE loc_69 (use{PtrOp} (LocInfoE loc_70 ((LocInfoE loc_71 (!{PtrOp} (LocInfoE loc_72 ("q")))) at{struct_message_queue} "first"))) ;
        locinfo: loc_63 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_63 ((LocInfoE loc_64 (use{PtrOp} (LocInfoE loc_65 ((LocInfoE loc_66 (!{PtrOp} (LocInfoE loc_67 ("head")))) at{struct_message} "next")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_68 (NULL)))
        then
        locinfo: loc_41 ;
          Goto "#2"
        else
        locinfo: loc_55 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_37 ;
        Return (LocInfoE loc_38 (use{PtrOp} (LocInfoE loc_39 ("head"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_41 ;
        LocInfoE loc_50 ((LocInfoE loc_51 (!{PtrOp} (LocInfoE loc_52 ("q")))) at{struct_message_queue} "first") <-{ PtrOp }
          LocInfoE loc_53 (NULL) ;
        locinfo: loc_42 ;
        LocInfoE loc_43 ((LocInfoE loc_44 (!{PtrOp} (LocInfoE loc_45 ("q")))) at{struct_message_queue} "last") <-{ PtrOp }
          LocInfoE loc_46 (&(LocInfoE loc_47 ((LocInfoE loc_48 (!{PtrOp} (LocInfoE loc_49 ("q")))) at{struct_message_queue} "first"))) ;
        locinfo: loc_37 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_55 ;
        LocInfoE loc_56 ((LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("q")))) at{struct_message_queue} "first") <-{ PtrOp }
          LocInfoE loc_59 (use{PtrOp} (LocInfoE loc_60 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("head")))) at{struct_message} "next"))) ;
        locinfo: loc_37 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [prio_level_init]. -/
  def impl_prio_level_init : function := {
    f_args := [
      ("bm", void*)
    ],
    f_local_vars := [
      ("lvl", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "lvl" <-{ IntOp i32 } LocInfoE loc_109 (i2v 0 i32) ;
        locinfo: loc_86 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_105 ;
        if{IntOp i32, none}: LocInfoE loc_105 ((LocInfoE loc_106 (use{IntOp i32} (LocInfoE loc_107 ("lvl")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_108 (i2v 4 i32)))
        then
        locinfo: loc_88 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_88 ;
        LocInfoE loc_97 ((LocInfoE loc_99 ((LocInfoE loc_100 (!{PtrOp} (LocInfoE loc_101 ("bm")))) at{struct_prio_bitmap} "bits")) at_offset{it_layout u64, PtrOp, IntOp i32} (LocInfoE loc_102 (use{IntOp i32} (LocInfoE loc_103 ("lvl"))))) <-{ IntOp u64 }
          LocInfoE loc_104 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_104 (i2v 0 i32))) ;
        locinfo: loc_89 ;
        Goto "__cerb_continue0"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> (
      <[ "__cerb_continue0" :=
        LocInfoE loc_91 ("lvl") <-{ IntOp i32 }
          (use{IntOp i32} (LocInfoE loc_94 ("lvl"))) +{IntOp i32, IntOp i32} (LocInfoE loc_95 (i2v 1 i32)) ;
        locinfo: loc_86 ;
        Goto "#1"
      ]> ∅))))
    )
  }

  /- Definition of function [highest_pending_priority]. -/
  def impl_highest_pending_priority (global___builtin_ffsll : loc): function := {
    f_args := [
      ("bm", void*)
    ],
    f_local_vars := [
      ("i", it_layout i32),
      ("first_bit", it_layout i32),
      ("offset", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "offset" <-{ IntOp i32 }
          LocInfoE loc_164 (UnOp NegOp (IntOp i32) (LocInfoE loc_165 (i2v 1 i32))) ;
        "i" <-{ IntOp i32 } LocInfoE loc_161 (i2v 0 i32) ;
        locinfo: loc_117 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_157 ;
        if{IntOp i32, none}: LocInfoE loc_157 ((LocInfoE loc_158 (use{IntOp i32} (LocInfoE loc_159 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_160 (i2v 4 i32)))
        then
        Goto "#2"
        else
        locinfo: loc_118 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "first_bit" <-{ IntOp i32 }
          LocInfoE loc_143 (Call (LocInfoE loc_145 (global___builtin_ffsll)) [ LocInfoE loc_146 (use{IntOp u64} (LocInfoE loc_148 ((LocInfoE loc_150 ((LocInfoE loc_151 (!{PtrOp} (LocInfoE loc_152 ("bm")))) at{struct_prio_bitmap} "bits")) at_offset{it_layout u64, PtrOp, IntOp i32} (LocInfoE loc_153 (use{IntOp i32} (LocInfoE loc_154 ("i"))))))) ]) ;
        locinfo: loc_141 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_141 (use{IntOp i32} (LocInfoE loc_142 ("first_bit")))
        then
        locinfo: loc_128 ;
          Goto "#5"
        else
        locinfo: loc_135 ;
          Goto "#6"
      ]> (
      <[ "#3" :=
        locinfo: loc_118 ;
        Return (LocInfoE loc_119 (UnOp NegOp (IntOp i32) (LocInfoE loc_120 (i2v 1 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_124 ;
        Goto "__cerb_continue1"
      ]> (
      <[ "#5" :=
        locinfo: loc_128 ;
        Return (LocInfoE loc_129 ((LocInfoE loc_130 (use{IntOp i32} (LocInfoE loc_131 ("first_bit")))) +{IntOp i32, IntOp i32} (LocInfoE loc_132 (use{IntOp i32} (LocInfoE loc_133 ("offset"))))))
      ]> (
      <[ "#6" :=
        locinfo: loc_135 ;
        LocInfoE loc_136 ("offset") <-{ IntOp i32 }
          LocInfoE loc_137 ((LocInfoE loc_138 (use{IntOp i32} (LocInfoE loc_139 ("offset")))) +{IntOp i32, IntOp i32} (LocInfoE loc_140 (i2v 64 i32))) ;
        locinfo: loc_124 ;
        Goto "#4"
      ]> (
      <[ "__cerb_continue1" :=
        LocInfoE loc_126 ("i") <-{ IntOp i32 }
          (use{IntOp i32} (LocInfoE loc_126 ("i"))) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        locinfo: loc_117 ;
        Goto "#1"
      ]> ∅)))))))
    )
  }

  /- Definition of function [priority_search_none_found]. -/
  def impl_priority_search_none_found : function := {
    f_args := [
      ("result", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_170 ;
        Return (LocInfoE loc_171 ((LocInfoE loc_172 (use{IntOp i32} (LocInfoE loc_173 ("result")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_174 (i2v 0 i32))))
      ]> ∅
    )
  }

  /- Definition of function [priority_level_set]. -/
  def impl_priority_level_set : function := {
    f_args := [
      ("bm", void*),
      ("prio", it_layout u8)
    ],
    f_local_vars := [
      ("bit", it_layout u8),
      ("word", it_layout u8)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "word" <-{ IntOp u8 }
          LocInfoE loc_209 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_209 ((LocInfoE loc_210 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_210 (use{IntOp u8} (LocInfoE loc_211 ("prio")))))) /{IntOp i32, IntOp i32} (LocInfoE loc_212 (i2v 64 i32))))) ;
        "bit" <-{ IntOp u8 }
          LocInfoE loc_203 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_203 ((LocInfoE loc_204 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_204 (use{IntOp u8} (LocInfoE loc_205 ("prio")))))) %{IntOp i32, IntOp i32} (LocInfoE loc_206 (i2v 64 i32))))) ;
        locinfo: loc_179 ;
        LocInfoE loc_181 ((LocInfoE loc_183 ((LocInfoE loc_184 (!{PtrOp} (LocInfoE loc_185 ("bm")))) at{struct_prio_bitmap} "bits")) at_offset{it_layout u64, PtrOp, IntOp u8} (LocInfoE loc_186 (use{IntOp u8} (LocInfoE loc_187 ("word"))))) <-{ IntOp u64 }
          LocInfoE loc_188 ((LocInfoE loc_189 (use{IntOp u64} (LocInfoE loc_191 ((LocInfoE loc_193 ((LocInfoE loc_194 (!{PtrOp} (LocInfoE loc_195 ("bm")))) at{struct_prio_bitmap} "bits")) at_offset{it_layout u64, PtrOp, IntOp u8} (LocInfoE loc_196 (use{IntOp u8} (LocInfoE loc_197 ("word")))))))) |{IntOp u64, IntOp u64} (LocInfoE loc_198 ((LocInfoE loc_199 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_200 (i2v 1 i32)))) <<{IntOp u64, IntOp u64} (LocInfoE loc_201 (UnOp (CastOp <| IntOp u64) (IntOp u8) (LocInfoE loc_201 (use{IntOp u8} (LocInfoE loc_202 ("bit"))))))))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [priority_level_clear]. -/
  def impl_priority_level_clear : function := {
    f_args := [
      ("bm", void*),
      ("prio", it_layout u8)
    ],
    f_local_vars := [
      ("bit", it_layout u8),
      ("word", it_layout u8)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "word" <-{ IntOp u8 }
          LocInfoE loc_250 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_250 ((LocInfoE loc_251 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_251 (use{IntOp u8} (LocInfoE loc_252 ("prio")))))) /{IntOp i32, IntOp i32} (LocInfoE loc_253 (i2v 64 i32))))) ;
        "bit" <-{ IntOp u8 }
          LocInfoE loc_244 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_244 ((LocInfoE loc_245 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_245 (use{IntOp u8} (LocInfoE loc_246 ("prio")))))) %{IntOp i32, IntOp i32} (LocInfoE loc_247 (i2v 64 i32))))) ;
        locinfo: loc_219 ;
        LocInfoE loc_221 ((LocInfoE loc_223 ((LocInfoE loc_224 (!{PtrOp} (LocInfoE loc_225 ("bm")))) at{struct_prio_bitmap} "bits")) at_offset{it_layout u64, PtrOp, IntOp u8} (LocInfoE loc_226 (use{IntOp u8} (LocInfoE loc_227 ("word"))))) <-{ IntOp u64 }
          LocInfoE loc_228 ((LocInfoE loc_229 (use{IntOp u64} (LocInfoE loc_231 ((LocInfoE loc_233 ((LocInfoE loc_234 (!{PtrOp} (LocInfoE loc_235 ("bm")))) at{struct_prio_bitmap} "bits")) at_offset{it_layout u64, PtrOp, IntOp u8} (LocInfoE loc_236 (use{IntOp u8} (LocInfoE loc_237 ("word")))))))) &{IntOp u64, IntOp u64} (LocInfoE loc_238 (UnOp NotIntOp (IntOp u64) (LocInfoE loc_239 ((LocInfoE loc_240 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_241 (i2v 1 i32)))) <<{IntOp u64, IntOp u64} (LocInfoE loc_242 (UnOp (CastOp <| IntOp u64) (IntOp u8) (LocInfoE loc_242 (use{IntOp u8} (LocInfoE loc_243 ("bit"))))))))))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [npfp_enqueue]. -/
  def impl_npfp_enqueue (global_message_identify_type global_message_queue_add global_priority_level_set : loc): function := {
    f_args := [
      ("sched", void*),
      ("msg", void*)
    ],
    f_local_vars := [
      ("msg_prio", it_layout u8)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_258 ;
        LocInfoE loc_297 ((LocInfoE loc_298 (!{PtrOp} (LocInfoE loc_299 ("msg")))) at{struct_message} "type") <-{ IntOp u8 }
          LocInfoE loc_300 (Call (LocInfoE loc_302 (global_message_identify_type)) [ LocInfoE loc_303 (use{PtrOp} (LocInfoE loc_304 ("msg"))) ]) ;
        "msg_prio" <-{ IntOp u8 }
          LocInfoE loc_283 (use{IntOp u8} (LocInfoE loc_284 ((LocInfoE loc_286 ((LocInfoE loc_288 ((LocInfoE loc_289 (!{PtrOp} (LocInfoE loc_290 ("sched")))) at{struct_npfp_scheduler} "callbacks")) at_offset{layout_of struct_callback, PtrOp, IntOp u8} (LocInfoE loc_291 (use{IntOp u8} (LocInfoE loc_292 ((LocInfoE loc_293 (!{PtrOp} (LocInfoE loc_294 ("msg")))) at{struct_message} "type")))))) at{struct_callback} "prio"))) ;
        locinfo: loc_260 ;
        expr: (LocInfoE loc_260 (Call (LocInfoE loc_271 (global_message_queue_add)) [ LocInfoE loc_272 (&(LocInfoE loc_274 ((LocInfoE loc_276 ((LocInfoE loc_277 (!{PtrOp} (LocInfoE loc_278 ("sched")))) at{struct_npfp_scheduler} "pending")) at_offset{layout_of struct_message_queue, PtrOp, IntOp u8} (LocInfoE loc_279 (use{IntOp u8} (LocInfoE loc_280 ("msg_prio"))))))) ,
        LocInfoE loc_281 (use{PtrOp} (LocInfoE loc_282 ("msg"))) ])) ;
        locinfo: loc_261 ;
        expr: (LocInfoE loc_261 (Call (LocInfoE loc_263 (global_priority_level_set)) [ LocInfoE loc_264 (&(LocInfoE loc_265 ((LocInfoE loc_266 (!{PtrOp} (LocInfoE loc_267 ("sched")))) at{struct_npfp_scheduler} "prio_levels"))) ,
        LocInfoE loc_268 (use{IntOp u8} (LocInfoE loc_269 ("msg_prio"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [npfp_dequeue]. -/
  def impl_npfp_dequeue (global_highest_pending_priority global_message_queue_empty global_message_queue_remove global_priority_level_clear global_priority_search_none_found : loc): function := {
    f_args := [
      ("sched", void*)
    ],
    f_local_vars := [
      ("msg", void*),
      ("top_prio", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "top_prio" <-{ IntOp i32 }
          LocInfoE loc_359 (Call (LocInfoE loc_361 (global_highest_pending_priority)) [ LocInfoE loc_362 (&(LocInfoE loc_363 ((LocInfoE loc_364 (!{PtrOp} (LocInfoE loc_365 ("sched")))) at{struct_npfp_scheduler} "prio_levels"))) ]) ;
        locinfo: loc_354 ;
        if{IntOp i32, none}: LocInfoE loc_354 (Call (LocInfoE loc_356 (global_priority_search_none_found)) [ LocInfoE loc_357 (use{IntOp i32} (LocInfoE loc_358 ("top_prio"))) ])
        then
        locinfo: loc_309 ;
          Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_309 ;
        Return (LocInfoE loc_310 (NULL))
      ]> (
      <[ "#2" :=
        "msg" <-{ PtrOp }
          LocInfoE loc_340 (Call (LocInfoE loc_342 (global_message_queue_remove)) [ LocInfoE loc_343 (&(LocInfoE loc_345 ((LocInfoE loc_347 ((LocInfoE loc_348 (!{PtrOp} (LocInfoE loc_349 ("sched")))) at{struct_npfp_scheduler} "pending")) at_offset{layout_of struct_message_queue, PtrOp, IntOp i32} (LocInfoE loc_350 (use{IntOp i32} (LocInfoE loc_351 ("top_prio"))))))) ]) ;
        locinfo: loc_328 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_328 (Call (LocInfoE loc_330 (global_message_queue_empty)) [ LocInfoE loc_331 (&(LocInfoE loc_333 ((LocInfoE loc_335 ((LocInfoE loc_336 (!{PtrOp} (LocInfoE loc_337 ("sched")))) at{struct_npfp_scheduler} "pending")) at_offset{layout_of struct_message_queue, PtrOp, IntOp i32} (LocInfoE loc_338 (use{IntOp i32} (LocInfoE loc_339 ("top_prio"))))))) ])
        then
        locinfo: loc_318 ;
          Goto "#4"
        else
        locinfo: loc_314 ;
          Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_314 ;
        Return (LocInfoE loc_315 (use{PtrOp} (LocInfoE loc_316 ("msg"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_318 ;
        expr: (LocInfoE loc_318 (Call (LocInfoE loc_320 (global_priority_level_clear)) [ LocInfoE loc_321 (&(LocInfoE loc_322 ((LocInfoE loc_323 (!{PtrOp} (LocInfoE loc_324 ("sched")))) at{struct_npfp_scheduler} "prio_levels"))) ,
        LocInfoE loc_325 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_325 (use{IntOp i32} (LocInfoE loc_326 ("top_prio"))))) ])) ;
        locinfo: loc_314 ;
        Goto "#3"
      ]> (
      <[ "#5" :=
        locinfo: loc_314 ;
        Goto "#3"
      ]> ∅)))))
    )
  }

  /- Definition of function [npfp_dispatch]. -/
  def impl_npfp_dispatch : function := {
    f_args := [
      ("sched", void*),
      ("msg", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_370 ;
        Return (LocInfoE loc_371 (Call (LocInfoE loc_373 (use{PtrOp} (LocInfoE loc_374 ((LocInfoE loc_376 ((LocInfoE loc_378 ((LocInfoE loc_379 (!{PtrOp} (LocInfoE loc_380 ("sched")))) at{struct_npfp_scheduler} "callbacks")) at_offset{layout_of struct_callback, PtrOp, IntOp u8} (LocInfoE loc_381 (use{IntOp u8} (LocInfoE loc_382 ((LocInfoE loc_383 (!{PtrOp} (LocInfoE loc_384 ("msg")))) at{struct_message} "type")))))) at{struct_callback} "f")))) [ LocInfoE loc_385 (use{PtrOp} (LocInfoE loc_386 ("msg"))) ]))
      ]> ∅
    )
  }

  /- Definition of function [fds_init]. -/
  def impl_fds_init (global_nop_callback global_prio_level_init : loc): function := {
    f_args := [
      ("fds", void*)
    ],
    f_local_vars := [
      ("prio", it_layout i32),
      ("typ", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_389 ;
        LocInfoE loc_490 ((LocInfoE loc_491 (!{PtrOp} (LocInfoE loc_492 ("fds")))) at{struct_fd_scheduler} "num_channels") <-{ IntOp u64 }
          LocInfoE loc_493 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_493 (i2v 0 i32))) ;
        locinfo: loc_390 ;
        expr: (LocInfoE loc_390 (Call (LocInfoE loc_484 (global_prio_level_init)) [ LocInfoE loc_485 (&(LocInfoE loc_486 ((LocInfoE loc_487 ((LocInfoE loc_488 (!{PtrOp} (LocInfoE loc_489 ("fds")))) at{struct_fd_scheduler} "sched")) at{struct_npfp_scheduler} "prio_levels"))) ])) ;
        "typ" <-{ IntOp i32 } LocInfoE loc_480 (i2v 0 i32) ;
        locinfo: loc_393 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_474 ;
        if{IntOp i32, none}: LocInfoE loc_474 ((LocInfoE loc_475 (use{IntOp i32} (LocInfoE loc_476 ("typ")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_477 ((LocInfoE loc_478 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_478 (i2v (max_int u8) u8)))) +{IntOp i32, IntOp i32} (LocInfoE loc_479 (i2v 1 i32)))))
        then
        locinfo: loc_452 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_452 ;
        LocInfoE loc_461 ((LocInfoE loc_463 ((LocInfoE loc_464 ((LocInfoE loc_465 (!{PtrOp} (LocInfoE loc_466 ("fds")))) at{struct_fd_scheduler} "sched")) at{struct_npfp_scheduler} "callbacks")) at_offset{layout_of struct_callback, PtrOp, IntOp i32} (LocInfoE loc_467 (use{IntOp i32} (LocInfoE loc_468 ("typ"))))) <-{ StructOp struct_callback ([ IntOp u8 , PtrOp ]) }
          StructInit struct_callback [
            ("prio", (LocInfoE loc_472 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_472 (i2v 0 i32))) : expr)) ,
            ("f", (LocInfoE loc_473 (global_nop_callback) : expr))
          ] ;
        locinfo: loc_453 ;
        Goto "__cerb_continue3"
      ]> (
      <[ "#3" :=
        "prio" <-{ IntOp i32 } LocInfoE loc_448 (i2v 0 i32) ;
        locinfo: loc_396 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_442 ;
        if{IntOp i32, none}: LocInfoE loc_442 ((LocInfoE loc_443 (use{IntOp i32} (LocInfoE loc_444 ("prio")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_445 ((LocInfoE loc_446 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_446 (i2v (max_int u8) u8)))) +{IntOp i32, IntOp i32} (LocInfoE loc_447 (i2v 1 i32)))))
        then
        locinfo: loc_398 ;
          Goto "#5"
        else
        Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_398 ;
        LocInfoE loc_429 ((LocInfoE loc_431 ((LocInfoE loc_432 ((LocInfoE loc_433 (!{PtrOp} (LocInfoE loc_434 ("fds")))) at{struct_fd_scheduler} "sched")) at{struct_npfp_scheduler} "pending")) at_offset{layout_of struct_message_queue, PtrOp, IntOp i32} (LocInfoE loc_435 (use{IntOp i32} (LocInfoE loc_436 ("prio"))))) <-{ StructOp struct_message_queue ([ PtrOp , PtrOp ]) }
          StructInit struct_message_queue [
            ("first", (LocInfoE loc_440 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_440 (NULL))) : expr)) ,
            ("last", (LocInfoE loc_441 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_441 (NULL))) : expr))
          ] ;
        locinfo: loc_399 ;
        LocInfoE loc_407 ((LocInfoE loc_409 ((LocInfoE loc_411 ((LocInfoE loc_412 ((LocInfoE loc_413 (!{PtrOp} (LocInfoE loc_414 ("fds")))) at{struct_fd_scheduler} "sched")) at{struct_npfp_scheduler} "pending")) at_offset{layout_of struct_message_queue, PtrOp, IntOp i32} (LocInfoE loc_415 (use{IntOp i32} (LocInfoE loc_416 ("prio")))))) at{struct_message_queue} "last") <-{ PtrOp }
          LocInfoE loc_417 (&(LocInfoE loc_418 ((LocInfoE loc_420 ((LocInfoE loc_422 ((LocInfoE loc_423 ((LocInfoE loc_424 (!{PtrOp} (LocInfoE loc_425 ("fds")))) at{struct_fd_scheduler} "sched")) at{struct_npfp_scheduler} "pending")) at_offset{layout_of struct_message_queue, PtrOp, IntOp i32} (LocInfoE loc_426 (use{IntOp i32} (LocInfoE loc_427 ("prio")))))) at{struct_message_queue} "first"))) ;
        locinfo: loc_400 ;
        Goto "__cerb_continue4"
      ]> (
      <[ "#6" :=
        Return (VOID)
      ]> (
      <[ "__cerb_continue3" :=
        LocInfoE loc_455 ("typ") <-{ IntOp i32 }
          (use{IntOp i32} (LocInfoE loc_458 ("typ"))) +{IntOp i32, IntOp i32} (LocInfoE loc_459 (i2v 1 i32)) ;
        locinfo: loc_393 ;
        Goto "#1"
      ]> (
      <[ "__cerb_continue4" :=
        LocInfoE loc_402 ("prio") <-{ IntOp i32 }
          (use{IntOp i32} (LocInfoE loc_405 ("prio"))) +{IntOp i32, IntOp i32} (LocInfoE loc_406 (i2v 1 i32)) ;
        locinfo: loc_396 ;
        Goto "#4"
      ]> ∅))))))))
    )
  }

  /- Definition of function [fds_add_channel]. -/
  def impl_fds_add_channel (global_fcntl : loc): function := {
    f_args := [
      ("fds", void*),
      ("fd", it_layout i32)
    ],
    f_local_vars := [
      ("err", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_496 ;
        assert{IntOp i32}: (LocInfoE loc_533 ((LocInfoE loc_534 (use{IntOp u64} (LocInfoE loc_535 ((LocInfoE loc_536 (!{PtrOp} (LocInfoE loc_537 ("fds")))) at{struct_fd_scheduler} "num_channels")))) <{IntOp u64, IntOp u64, i32} (LocInfoE loc_538 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_538 (i2v 16 i32)))))) ;
        "err" <-{ IntOp i32 }
          LocInfoE loc_524 (Call (LocInfoE loc_526 (global_fcntl)) [ LocInfoE loc_527 (use{IntOp i32} (LocInfoE loc_528 ("fd"))) ,
          LocInfoE loc_529 (i2v 4 i32) , LocInfoE loc_530 (i2v 2048 i32) ]) ;
        locinfo: loc_522 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_522 (use{IntOp i32} (LocInfoE loc_523 ("err")))
        then
        locinfo: loc_518 ;
          Goto "#2"
        else
        locinfo: loc_499 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_499 ;
        LocInfoE loc_507 ((LocInfoE loc_509 ((LocInfoE loc_510 (!{PtrOp} (LocInfoE loc_511 ("fds")))) at{struct_fd_scheduler} "input_channels")) at_offset{it_layout i32, PtrOp, IntOp u64} (LocInfoE loc_512 (use{IntOp u64} (LocInfoE loc_513 ((LocInfoE loc_514 (!{PtrOp} (LocInfoE loc_515 ("fds")))) at{struct_fd_scheduler} "num_channels"))))) <-{ IntOp i32 }
          LocInfoE loc_516 (use{IntOp i32} (LocInfoE loc_517 ("fd"))) ;
        locinfo: loc_500 ;
        LocInfoE loc_503 ((LocInfoE loc_504 (!{PtrOp} (LocInfoE loc_505 ("fds")))) at{struct_fd_scheduler} "num_channels") <-{ IntOp u64 }
          LocInfoE loc_500 ((LocInfoE loc_500 (use{IntOp u64} (LocInfoE loc_503 ((LocInfoE loc_504 (!{PtrOp} (LocInfoE loc_505 ("fds")))) at{struct_fd_scheduler} "num_channels")))) +{IntOp u64, IntOp u64} (LocInfoE loc_500 (i2v 1 u64))) ;
        locinfo: loc_501 ;
        Return (LocInfoE loc_502 (i2v 0 i32))
      ]> (
      <[ "#2" :=
        locinfo: loc_518 ;
        Return (LocInfoE loc_519 (use{IntOp i32} (LocInfoE loc_520 ("err"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_499 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [fds_set_callback]. -/
  def impl_fds_set_callback : function := {
    f_args := [
      ("fds", void*),
      ("type", it_layout u8),
      ("f", void*),
      ("prio", it_layout u8)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_541 ;
        LocInfoE loc_543 ((LocInfoE loc_545 ((LocInfoE loc_546 ((LocInfoE loc_547 (!{PtrOp} (LocInfoE loc_548 ("fds")))) at{struct_fd_scheduler} "sched")) at{struct_npfp_scheduler} "callbacks")) at_offset{layout_of struct_callback, PtrOp, IntOp u8} (LocInfoE loc_549 (use{IntOp u8} (LocInfoE loc_550 ("type"))))) <-{ StructOp struct_callback ([ IntOp u8 , PtrOp ]) }
          StructInit struct_callback [
            ("prio", (LocInfoE loc_554 (use{IntOp u8} (LocInfoE loc_555 ("prio"))) : expr)) ,
            ("f", (LocInfoE loc_556 (use{PtrOp} (LocInfoE loc_557 ("f"))) : expr))
          ] ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [fds_run]. -/
  def impl_fds_run (global_check_channels_until_empty global_free global_npfp_dequeue global_npfp_dispatch : loc): function := {
    f_args := [
      ("fds", void*)
    ],
    f_local_vars := [
      ("msg", void*),
      ("err", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_561 ;
        assert{IntOp i32}: (LocInfoE loc_619 ((LocInfoE loc_620 (use{IntOp u64} (LocInfoE loc_621 ((LocInfoE loc_622 (!{PtrOp} (LocInfoE loc_623 ("fds")))) at{struct_fd_scheduler} "num_channels")))) >{IntOp u64, IntOp u64, i32} (LocInfoE loc_624 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_624 (i2v 0 i32)))))) ;
        locinfo: loc_562 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_618 ;
        if{IntOp i32, none}: LocInfoE loc_618 (i2v 1 i32)
        then
        locinfo: loc_564 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#10" :=
        locinfo: loc_562 ;
        Goto "#6"
      ]> (
      <[ "#11" :=
        locinfo: loc_570 ;
        Goto "#7"
      ]> (
      <[ "#2" :=
        locinfo: loc_564 ;
        Goto "#5"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_614 ;
        if{IntOp i32, none}: LocInfoE loc_614 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_616 (use{IntOp i32} (LocInfoE loc_617 ("err")))))
        then
        locinfo: loc_564 ;
          Goto "#5"
        else
        locinfo: loc_562 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_567 ;
        LocInfoE loc_608 ("err") <-{ IntOp i32 }
          LocInfoE loc_609 (Call (LocInfoE loc_611 (global_check_channels_until_empty)) [ LocInfoE loc_612 (use{PtrOp} (LocInfoE loc_613 ("fds"))) ]) ;
        "msg" <-{ PtrOp }
          LocInfoE loc_599 (Call (LocInfoE loc_601 (global_npfp_dequeue)) [ LocInfoE loc_602 (&(LocInfoE loc_603 ((LocInfoE loc_604 (!{PtrOp} (LocInfoE loc_605 ("fds")))) at{struct_fd_scheduler} "sched"))) ]) ;
        locinfo: loc_595 ;
        if{IntOp i32, some "#7"}: LocInfoE loc_595 ((UnOp (CastOp <| PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_597 (use{PtrOp} (LocInfoE loc_598 ("msg")))))
        then
        locinfo: loc_562 ;
          Goto "#10"
        else
        locinfo: loc_570 ;
          Goto "#11"
      ]> (
      <[ "#6" :=
        locinfo: loc_562 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_570 ;
        LocInfoE loc_583 ("err") <-{ IntOp i32 }
          LocInfoE loc_584 (Call (LocInfoE loc_586 (global_npfp_dispatch)) [ LocInfoE loc_587 (&(LocInfoE loc_588 ((LocInfoE loc_589 (!{PtrOp} (LocInfoE loc_590 ("fds")))) at{struct_fd_scheduler} "sched"))) ,
          LocInfoE loc_591 (use{PtrOp} (LocInfoE loc_592 ("msg"))) ]) ;
        locinfo: loc_571 ;
        expr: (LocInfoE loc_571 (Call (LocInfoE loc_580 (global_free)) [ LocInfoE loc_581 (use{PtrOp} (LocInfoE loc_582 ("msg"))) ])) ;
        locinfo: loc_577 ;
        if{IntOp i32, none}: LocInfoE loc_577 (use{IntOp i32} (LocInfoE loc_578 ("err")))
        then
        locinfo: loc_573 ;
          Goto "#8"
        else
        Goto "#9"
      ]> (
      <[ "#8" :=
        locinfo: loc_573 ;
        Return (LocInfoE loc_574 (use{IntOp i32} (LocInfoE loc_575 ("err"))))
      ]> (
      <[ "#9" :=
        Goto "#4"
      ]> ∅)))))))))))
    )
  }

  /- Definition of function [safe_exit]. -/
  def impl_safe_exit : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_627 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_631 ;
        if{IntOp i32, none}: LocInfoE loc_631 (i2v 1 i32)
        then
        locinfo: loc_627 ;
          Goto "#2"
        else
        locinfo: loc_628 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_627 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_628 ;
        Return (LocInfoE loc_629 (i2v 0 i32))
      ]> ∅)))
    )
  }

  /- Definition of function [xmalloc]. -/
  def impl_xmalloc (global_malloc global_safe_exit : loc): function := {
    f_args := [
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
      ("p", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "p" <-{ PtrOp }
          LocInfoE loc_648 (Call (LocInfoE loc_650 (global_malloc)) [ LocInfoE loc_651 (use{IntOp size_t} (LocInfoE loc_652 ("sz"))) ]) ;
        locinfo: loc_644 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_644 ((LocInfoE loc_645 (use{PtrOp} (LocInfoE loc_646 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_647 (NULL)))
        then
        locinfo: loc_640 ;
          Goto "#2"
        else
        locinfo: loc_636 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_636 ;
        Return (LocInfoE loc_637 (use{PtrOp} (LocInfoE loc_638 ("p"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_640 ;
        expr: (LocInfoE loc_640 (Call (LocInfoE loc_642 (global_safe_exit)) [  ])) ;
        locinfo: loc_636 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_636 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [nop_callback]. -/
  def impl_nop_callback : function := {
    f_args := [
      ("_", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_657 ;
        Return (LocInfoE loc_658 (i2v 0 i32))
      ]> ∅
    )
  }

  /- Definition of function [receive_one_message]. -/
  def impl_receive_one_message (global_free global_npfp_enqueue global_read global_xmalloc : loc): function := {
    f_args := [
      ("fds", void*),
      ("fd", it_layout i32)
    ],
    f_local_vars := [
      ("msg", void*),
      ("n", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "msg" <-{ PtrOp }
          LocInfoE loc_716 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_716 (Call (LocInfoE loc_718 (global_xmalloc)) [ LocInfoE loc_719 (i2v (layout_of struct_message).ly_size size_t) ]))) ;
        locinfo: loc_662 ;
        assert{PtrOp}: (LocInfoE loc_714 (use{PtrOp} (LocInfoE loc_715 ("msg")))) ;
        "n" <-{ IntOp i32 }
          LocInfoE loc_696 (UnOp (CastOp <| IntOp i32) (IntOp i64) (LocInfoE loc_696 (Call (LocInfoE loc_698 (global_read)) [ LocInfoE loc_699 (use{IntOp i32} (LocInfoE loc_700 ("fd"))) ,
          LocInfoE loc_701 (&(LocInfoE loc_702 ((LocInfoE loc_703 (!{PtrOp} (LocInfoE loc_704 ("msg")))) at{struct_message} "data"))) ,
          LocInfoE loc_705 ((LocInfoE loc_706 ((LocInfoE loc_707 ((LocInfoE loc_708 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_708 (i2v 4096 i32)))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_709 (i2v (it_layout u8).ly_size size_t)))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_710 (i2v (it_layout size_t).ly_size size_t)))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_711 (i2v (void*).ly_size size_t))) ]))) ;
        locinfo: loc_692 ;
        if{IntOp i32, none}: LocInfoE loc_692 ((LocInfoE loc_693 (use{IntOp i32} (LocInfoE loc_694 ("n")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_695 (i2v 0 i32)))
        then
        locinfo: loc_666 ;
          Goto "#1"
        else
        locinfo: loc_675 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_666 ;
        expr: (LocInfoE loc_666 (Call (LocInfoE loc_671 (global_free)) [ LocInfoE loc_672 (use{PtrOp} (LocInfoE loc_673 ("msg"))) ])) ;
        locinfo: loc_667 ;
        Return (LocInfoE loc_668 (use{IntOp i32} (LocInfoE loc_669 ("n"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_675 ;
        LocInfoE loc_687 ((LocInfoE loc_688 (!{PtrOp} (LocInfoE loc_689 ("msg")))) at{struct_message} "len") <-{ IntOp size_t }
          LocInfoE loc_690 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_690 (use{IntOp i32} (LocInfoE loc_691 ("n"))))) ;
        locinfo: loc_676 ;
        expr: (LocInfoE loc_676 (Call (LocInfoE loc_680 (global_npfp_enqueue)) [ LocInfoE loc_681 (&(LocInfoE loc_682 ((LocInfoE loc_683 (!{PtrOp} (LocInfoE loc_684 ("fds")))) at{struct_fd_scheduler} "sched"))) ,
        LocInfoE loc_685 (use{PtrOp} (LocInfoE loc_686 ("msg"))) ])) ;
        locinfo: loc_677 ;
        Return (LocInfoE loc_678 (i2v 0 i32))
      ]> ∅))
    )
  }

  /- Definition of function [receive_messages]. -/
  def impl_receive_messages (global___builtin_errno global_receive_one_message : loc): function := {
    f_args := [
      ("fds", void*),
      ("fd", it_layout i32)
    ],
    f_local_vars := [
      ("err", it_layout i32),
      ("non_empty", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "non_empty" <-{ IntOp i32 } LocInfoE loc_773 (i2v 0 i32) ;
        locinfo: loc_726 ;
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_769 ;
        if{IntOp i32, none}: LocInfoE loc_769 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_771 (use{IntOp i32} (LocInfoE loc_772 ("err")))))
        then
        locinfo: loc_726 ;
          Goto "#2"
        else
        locinfo: loc_734 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_751 ;
        LocInfoE loc_761 ("err") <-{ IntOp i32 }
          LocInfoE loc_762 (Call (LocInfoE loc_764 (global_receive_one_message)) [ LocInfoE loc_765 (use{PtrOp} (LocInfoE loc_766 ("fds"))) ,
          LocInfoE loc_767 (use{IntOp i32} (LocInfoE loc_768 ("fd"))) ]) ;
        locinfo: loc_757 ;
        if{IntOp i32, none}: LocInfoE loc_757 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_759 (use{IntOp i32} (LocInfoE loc_760 ("err")))))
        then
        locinfo: loc_753 ;
          Goto "#6"
        else
        Goto "#7"
      ]> (
      <[ "#3" :=
        locinfo: loc_734 ;
        if{IntOp i32, none}: LocInfoE loc_734 ((LocInfoE loc_735 ((LocInfoE loc_736 (use{IntOp i32} (LocInfoE loc_738 (LValue (LocInfoE loc_738 (Call (LocInfoE loc_740 (global___builtin_errno)) [  ])))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_741 (i2v 80 i32)))) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_742 ((LocInfoE loc_743 (use{IntOp i32} (LocInfoE loc_745 (LValue (LocInfoE loc_745 (Call (LocInfoE loc_747 (global___builtin_errno)) [  ])))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_748 (i2v 9 i32)))))
        then
        locinfo: loc_728 ;
          Goto "#4"
        else
        locinfo: loc_731 ;
          Goto "#5"
      ]> (
      <[ "#4" :=
        locinfo: loc_728 ;
        Return (LocInfoE loc_729 (use{IntOp i32} (LocInfoE loc_730 ("non_empty"))))
      ]> (
      <[ "#5" :=
        locinfo: loc_731 ;
        Return (LocInfoE loc_732 (use{IntOp i32} (LocInfoE loc_733 ("err"))))
      ]> (
      <[ "#6" :=
        locinfo: loc_753 ;
        LocInfoE loc_754 ("non_empty") <-{ IntOp i32 }
          LocInfoE loc_755 (i2v 1 i32) ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        Goto "#1"
      ]> ∅)))))))
    )
  }

  /- Definition of function [check_channels]. -/
  def impl_check_channels (global_receive_messages : loc): function := {
    f_args := [
      ("fds", void*)
    ],
    f_local_vars := [
      ("ch", it_layout u64),
      ("fd", it_layout i32),
      ("flag", it_layout i32),
      ("err", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "flag" <-{ IntOp i32 } LocInfoE loc_837 (i2v 0 i32) ;
        "ch" <-{ IntOp u64 }
          LocInfoE loc_834 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_834 (i2v 0 i32))) ;
        locinfo: loc_781 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_827 ;
        if{IntOp i32, none}: LocInfoE loc_827 ((LocInfoE loc_828 (use{IntOp u64} (LocInfoE loc_829 ("ch")))) <{IntOp u64, IntOp u64, i32} (LocInfoE loc_830 (use{IntOp u64} (LocInfoE loc_831 ((LocInfoE loc_832 (!{PtrOp} (LocInfoE loc_833 ("fds")))) at{struct_fd_scheduler} "num_channels")))))
        then
        locinfo: loc_786 ;
          Goto "#2"
        else
        locinfo: loc_782 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_786 ;
        LocInfoE loc_817 ("fd") <-{ IntOp i32 }
          LocInfoE loc_818 (use{IntOp i32} (LocInfoE loc_820 ((LocInfoE loc_822 ((LocInfoE loc_823 (!{PtrOp} (LocInfoE loc_824 ("fds")))) at{struct_fd_scheduler} "input_channels")) at_offset{it_layout i32, PtrOp, IntOp u64} (LocInfoE loc_825 (use{IntOp u64} (LocInfoE loc_826 ("ch"))))))) ;
        locinfo: loc_787 ;
        LocInfoE loc_809 ("err") <-{ IntOp i32 }
          LocInfoE loc_810 (Call (LocInfoE loc_812 (global_receive_messages)) [ LocInfoE loc_813 (use{PtrOp} (LocInfoE loc_814 ("fds"))) ,
          LocInfoE loc_815 (use{IntOp i32} (LocInfoE loc_816 ("fd"))) ]) ;
        locinfo: loc_805 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_805 ((LocInfoE loc_806 (use{IntOp i32} (LocInfoE loc_807 ("err")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_808 (i2v 0 i32)))
        then
        locinfo: loc_801 ;
          Goto "#8"
        else
        locinfo: loc_797 ;
          Goto "#9"
      ]> (
      <[ "#3" :=
        locinfo: loc_782 ;
        Return (LocInfoE loc_783 (use{IntOp i32} (LocInfoE loc_784 ("flag"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_797 ;
        if{IntOp i32, some "#5"}: LocInfoE loc_797 ((LocInfoE loc_798 (use{IntOp i32} (LocInfoE loc_799 ("err")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_800 (i2v 0 i32)))
        then
        locinfo: loc_793 ;
          Goto "#6"
        else
        locinfo: loc_790 ;
          Goto "#7"
      ]> (
      <[ "#5" :=
        locinfo: loc_790 ;
        Goto "__cerb_continue6"
      ]> (
      <[ "#6" :=
        locinfo: loc_793 ;
        LocInfoE loc_794 ("flag") <-{ IntOp i32 }
          LocInfoE loc_795 (i2v 1 i32) ;
        locinfo: loc_790 ;
        Goto "#5"
      ]> (
      <[ "#7" :=
        locinfo: loc_790 ;
        Goto "#5"
      ]> (
      <[ "#8" :=
        locinfo: loc_801 ;
        Return (LocInfoE loc_802 (use{IntOp i32} (LocInfoE loc_803 ("err"))))
      ]> (
      <[ "#9" :=
        locinfo: loc_797 ;
        Goto "#4"
      ]> (
      <[ "__cerb_continue6" :=
        LocInfoE loc_792 ("ch") <-{ IntOp u64 }
          (use{IntOp u64} (LocInfoE loc_792 ("ch"))) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        locinfo: loc_781 ;
        Goto "#1"
      ]> ∅))))))))))
    )
  }

  /- Definition of function [check_channels_until_empty]. -/
  def impl_check_channels_until_empty (global_check_channels : loc): function := {
    f_args := [
      ("fds", void*)
    ],
    f_local_vars := [
      ("err", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_843 ;
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_865 ;
        if{IntOp i32, none}: LocInfoE loc_865 ((LocInfoE loc_866 (use{IntOp i32} (LocInfoE loc_867 ("err")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_868 (i2v 0 i32)))
        then
        locinfo: loc_843 ;
          Goto "#2"
        else
        locinfo: loc_844 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_849 ;
        LocInfoE loc_859 ("err") <-{ IntOp i32 }
          LocInfoE loc_860 (Call (LocInfoE loc_862 (global_check_channels)) [ LocInfoE loc_863 (use{PtrOp} (LocInfoE loc_864 ("fds"))) ]) ;
        locinfo: loc_855 ;
        if{IntOp i32, none}: LocInfoE loc_855 ((LocInfoE loc_856 (use{IntOp i32} (LocInfoE loc_857 ("err")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_858 (i2v 0 i32)))
        then
        locinfo: loc_851 ;
          Goto "#4"
        else
        Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_844 ;
        Return (LocInfoE loc_845 (use{IntOp i32} (LocInfoE loc_846 ("err"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_851 ;
        Return (LocInfoE loc_852 (use{IntOp i32} (LocInfoE loc_853 ("err"))))
      ]> (
      <[ "#5" :=
        Goto "#1"
      ]> ∅)))))
    )
  }
end code
end RefinedCExamples.examples.scheduler.src.fdsched.generated_code
