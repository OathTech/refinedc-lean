import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.tests.generated_code
/- Generated from [examples/tests.c]. -/
section code
  def file_0 : String := "include/assume.h"
  def file_1 : String := "examples/tests.c"
  def file_2 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_2 66 2 66 47
  def loc_3 : location_info := LocationInfo file_2 66 9 66 46
  def loc_4 : location_info := LocationInfo file_2 66 9 66 32
  def loc_5 : location_info := LocationInfo file_2 66 33 66 37
  def loc_6 : location_info := LocationInfo file_2 66 33 66 37
  def loc_7 : location_info := LocationInfo file_2 66 39 66 45
  def loc_8 : location_info := LocationInfo file_2 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 14 2 14 12
  def loc_12 : location_info := LocationInfo file_0 19 2 19 11
  def loc_13 : location_info := LocationInfo file_0 19 9 19 10
  def loc_14 : location_info := LocationInfo file_0 14 10 14 12
  def loc_15 : location_info := LocationInfo file_0 14 8 14 9
  def loc_18 : location_info := LocationInfo file_1 25 2 25 19
  def loc_19 : location_info := LocationInfo file_1 26 2 26 13
  def loc_20 : location_info := LocationInfo file_1 27 2 27 12
  def loc_21 : location_info := LocationInfo file_1 28 2 28 14
  def loc_22 : location_info := LocationInfo file_1 29 2 29 13
  def loc_23 : location_info := LocationInfo file_1 31 2 31 21
  def loc_24 : location_info := LocationInfo file_1 32 2 32 21
  def loc_25 : location_info := LocationInfo file_1 33 2 33 21
  def loc_26 : location_info := LocationInfo file_1 34 2 34 21
  def loc_27 : location_info := LocationInfo file_1 35 2 35 21
  def loc_28 : location_info := LocationInfo file_1 37 2 37 17
  def loc_29 : location_info := LocationInfo file_1 38 2 38 16
  def loc_30 : location_info := LocationInfo file_1 39 2 39 16
  def loc_31 : location_info := LocationInfo file_1 40 2 40 16
  def loc_32 : location_info := LocationInfo file_1 41 2 41 16
  def loc_33 : location_info := LocationInfo file_1 43 2 43 9
  def loc_35 : location_info := LocationInfo file_1 41 9 41 16
  def loc_37 : location_info := LocationInfo file_1 41 2 41 16
  def loc_38 : location_info := LocationInfo file_1 41 5 41 7
  def loc_40 : location_info := LocationInfo file_1 41 6 41 7
  def loc_41 : location_info := LocationInfo file_1 41 6 41 7
  def loc_42 : location_info := LocationInfo file_1 40 9 40 16
  def loc_44 : location_info := LocationInfo file_1 40 2 40 16
  def loc_45 : location_info := LocationInfo file_1 40 5 40 7
  def loc_47 : location_info := LocationInfo file_1 40 6 40 7
  def loc_48 : location_info := LocationInfo file_1 40 6 40 7
  def loc_49 : location_info := LocationInfo file_1 39 9 39 16
  def loc_51 : location_info := LocationInfo file_1 39 2 39 16
  def loc_52 : location_info := LocationInfo file_1 39 5 39 7
  def loc_54 : location_info := LocationInfo file_1 39 6 39 7
  def loc_55 : location_info := LocationInfo file_1 39 6 39 7
  def loc_56 : location_info := LocationInfo file_1 38 9 38 16
  def loc_58 : location_info := LocationInfo file_1 38 2 38 16
  def loc_59 : location_info := LocationInfo file_1 38 5 38 7
  def loc_61 : location_info := LocationInfo file_1 38 6 38 7
  def loc_62 : location_info := LocationInfo file_1 38 6 38 7
  def loc_63 : location_info := LocationInfo file_1 37 10 37 17
  def loc_65 : location_info := LocationInfo file_1 37 2 37 17
  def loc_66 : location_info := LocationInfo file_1 37 5 37 8
  def loc_68 : location_info := LocationInfo file_1 37 6 37 8
  def loc_69 : location_info := LocationInfo file_1 37 6 37 8
  def loc_70 : location_info := LocationInfo file_1 35 14 35 21
  def loc_72 : location_info := LocationInfo file_1 35 2 35 21
  def loc_73 : location_info := LocationInfo file_1 35 5 35 12
  def loc_74 : location_info := LocationInfo file_1 35 5 35 7
  def loc_75 : location_info := LocationInfo file_1 35 5 35 7
  def loc_76 : location_info := LocationInfo file_1 35 11 35 12
  def loc_77 : location_info := LocationInfo file_1 35 11 35 12
  def loc_78 : location_info := LocationInfo file_1 34 14 34 21
  def loc_80 : location_info := LocationInfo file_1 34 2 34 21
  def loc_81 : location_info := LocationInfo file_1 34 5 34 12
  def loc_82 : location_info := LocationInfo file_1 34 5 34 7
  def loc_83 : location_info := LocationInfo file_1 34 5 34 7
  def loc_84 : location_info := LocationInfo file_1 34 11 34 12
  def loc_85 : location_info := LocationInfo file_1 34 11 34 12
  def loc_86 : location_info := LocationInfo file_1 33 14 33 21
  def loc_88 : location_info := LocationInfo file_1 33 2 33 21
  def loc_89 : location_info := LocationInfo file_1 33 5 33 12
  def loc_90 : location_info := LocationInfo file_1 33 5 33 7
  def loc_91 : location_info := LocationInfo file_1 33 5 33 7
  def loc_92 : location_info := LocationInfo file_1 33 11 33 12
  def loc_93 : location_info := LocationInfo file_1 33 11 33 12
  def loc_94 : location_info := LocationInfo file_1 32 14 32 21
  def loc_96 : location_info := LocationInfo file_1 32 2 32 21
  def loc_97 : location_info := LocationInfo file_1 32 5 32 12
  def loc_98 : location_info := LocationInfo file_1 32 5 32 7
  def loc_99 : location_info := LocationInfo file_1 32 5 32 7
  def loc_100 : location_info := LocationInfo file_1 32 11 32 12
  def loc_101 : location_info := LocationInfo file_1 32 11 32 12
  def loc_102 : location_info := LocationInfo file_1 31 14 31 21
  def loc_104 : location_info := LocationInfo file_1 31 2 31 21
  def loc_105 : location_info := LocationInfo file_1 31 5 31 12
  def loc_106 : location_info := LocationInfo file_1 31 5 31 7
  def loc_107 : location_info := LocationInfo file_1 31 5 31 7
  def loc_108 : location_info := LocationInfo file_1 31 11 31 12
  def loc_109 : location_info := LocationInfo file_1 31 11 31 12
  def loc_110 : location_info := LocationInfo file_1 29 11 29 12
  def loc_113 : location_info := LocationInfo file_1 28 12 28 13
  def loc_116 : location_info := LocationInfo file_1 27 10 27 11
  def loc_119 : location_info := LocationInfo file_1 26 11 26 12
  def loc_122 : location_info := LocationInfo file_1 25 17 25 18
  def loc_127 : location_info := LocationInfo file_1 48 2 48 11
  def loc_128 : location_info := LocationInfo file_1 48 9 48 10
  def loc_131 : location_info := LocationInfo file_1 56 2 56 16
  def loc_132 : location_info := LocationInfo file_1 57 2 57 27
  def loc_133 : location_info := LocationInfo file_1 58 2 58 92
  def loc_134 : location_info := LocationInfo file_1 58 9 58 90
  def loc_135 : location_info := LocationInfo file_1 58 9 58 85
  def loc_136 : location_info := LocationInfo file_1 58 10 58 34
  def loc_137 : location_info := LocationInfo file_1 58 10 58 16
  def loc_138 : location_info := LocationInfo file_1 58 11 58 16
  def loc_139 : location_info := LocationInfo file_1 58 20 58 34
  def loc_140 : location_info := LocationInfo file_1 58 37 58 80
  def loc_141 : location_info := LocationInfo file_1 58 37 58 76
  def loc_142 : location_info := LocationInfo file_1 58 38 58 47
  def loc_143 : location_info := LocationInfo file_1 58 38 58 45
  def loc_144 : location_info := LocationInfo file_1 58 38 58 45
  def loc_145 : location_info := LocationInfo file_1 58 50 58 59
  def loc_146 : location_info := LocationInfo file_1 58 50 58 57
  def loc_147 : location_info := LocationInfo file_1 58 50 58 57
  def loc_148 : location_info := LocationInfo file_1 58 62 58 75
  def loc_149 : location_info := LocationInfo file_1 58 62 58 73
  def loc_150 : location_info := LocationInfo file_1 58 62 58 73
  def loc_151 : location_info := LocationInfo file_1 58 79 58 80
  def loc_152 : location_info := LocationInfo file_1 58 83 58 84
  def loc_153 : location_info := LocationInfo file_1 58 89 58 90
  def loc_154 : location_info := LocationInfo file_1 57 9 57 25
  def loc_155 : location_info := LocationInfo file_1 57 9 57 20
  def loc_156 : location_info := LocationInfo file_1 57 10 57 11
  def loc_157 : location_info := LocationInfo file_1 57 14 57 15
  def loc_158 : location_info := LocationInfo file_1 57 18 57 19
  def loc_159 : location_info := LocationInfo file_1 57 24 57 25
  def loc_160 : location_info := LocationInfo file_1 56 14 56 15
  def loc_165 : location_info := LocationInfo file_1 63 2 63 30
  def loc_166 : location_info := LocationInfo file_1 64 2 64 17
  def loc_167 : location_info := LocationInfo file_1 64 9 64 15
  def loc_168 : location_info := LocationInfo file_1 64 9 64 10
  def loc_169 : location_info := LocationInfo file_1 64 14 64 15
  def loc_170 : location_info := LocationInfo file_1 63 2 63 29
  def loc_171 : location_info := LocationInfo file_1 63 3 63 7
  def loc_173 : location_info := LocationInfo file_1 63 5 63 6
  def loc_174 : location_info := LocationInfo file_1 63 10 63 24
  def loc_175 : location_info := LocationInfo file_1 63 10 63 21
  def loc_176 : location_info := LocationInfo file_1 63 10 63 19
  def loc_177 : location_info := LocationInfo file_1 63 10 63 19
  def loc_178 : location_info := LocationInfo file_1 63 23 63 24
  def loc_179 : location_info := LocationInfo file_1 63 27 63 28
  def loc_182 : location_info := LocationInfo file_1 70 2 70 29
  def loc_183 : location_info := LocationInfo file_1 71 2 71 30
  def loc_184 : location_info := LocationInfo file_1 72 2 72 39
  def loc_185 : location_info := LocationInfo file_1 73 2 73 41
  def loc_186 : location_info := LocationInfo file_1 74 2 74 41
  def loc_187 : location_info := LocationInfo file_1 75 2 75 37
  def loc_188 : location_info := LocationInfo file_1 76 2 76 33
  def loc_189 : location_info := LocationInfo file_1 77 2 77 38
  def loc_190 : location_info := LocationInfo file_1 80 2 80 21
  def loc_191 : location_info := LocationInfo file_1 81 2 81 19
  def loc_192 : location_info := LocationInfo file_1 81 9 81 17
  def loc_193 : location_info := LocationInfo file_1 81 9 81 11
  def loc_194 : location_info := LocationInfo file_1 81 10 81 11
  def loc_195 : location_info := LocationInfo file_1 81 15 81 17
  def loc_196 : location_info := LocationInfo file_1 81 16 81 17
  def loc_197 : location_info := LocationInfo file_1 80 9 80 19
  def loc_198 : location_info := LocationInfo file_1 80 9 80 14
  def loc_199 : location_info := LocationInfo file_1 80 10 80 14
  def loc_200 : location_info := LocationInfo file_1 80 12 80 13
  def loc_201 : location_info := LocationInfo file_1 80 18 80 19
  def loc_202 : location_info := LocationInfo file_1 77 9 77 36
  def loc_203 : location_info := LocationInfo file_1 77 9 77 22
  def loc_204 : location_info := LocationInfo file_1 77 9 77 22
  def loc_205 : location_info := LocationInfo file_1 77 26 77 36
  def loc_206 : location_info := LocationInfo file_1 76 9 76 31
  def loc_207 : location_info := LocationInfo file_1 76 9 76 23
  def loc_208 : location_info := LocationInfo file_1 76 9 76 23
  def loc_209 : location_info := LocationInfo file_1 76 27 76 31
  def loc_210 : location_info := LocationInfo file_1 75 9 75 35
  def loc_211 : location_info := LocationInfo file_1 75 9 75 21
  def loc_212 : location_info := LocationInfo file_1 75 9 75 21
  def loc_213 : location_info := LocationInfo file_1 75 25 75 35
  def loc_214 : location_info := LocationInfo file_1 74 31 74 40
  def loc_215 : location_info := LocationInfo file_1 74 31 74 32
  def loc_216 : location_info := LocationInfo file_1 74 31 74 32
  def loc_217 : location_info := LocationInfo file_1 74 35 74 40
  def loc_218 : location_info := LocationInfo file_1 74 36 74 40
  def loc_219 : location_info := LocationInfo file_1 74 36 74 40
  def loc_222 : location_info := LocationInfo file_1 73 32 73 40
  def loc_223 : location_info := LocationInfo file_1 73 32 73 33
  def loc_224 : location_info := LocationInfo file_1 73 32 73 33
  def loc_225 : location_info := LocationInfo file_1 73 36 73 40
  def loc_226 : location_info := LocationInfo file_1 73 36 73 40
  def loc_229 : location_info := LocationInfo file_1 72 30 72 38
  def loc_230 : location_info := LocationInfo file_1 72 30 72 31
  def loc_231 : location_info := LocationInfo file_1 72 30 72 31
  def loc_232 : location_info := LocationInfo file_1 72 34 72 38
  def loc_233 : location_info := LocationInfo file_1 72 34 72 38
  def loc_236 : location_info := LocationInfo file_1 71 19 71 29
  def loc_239 : location_info := LocationInfo file_1 70 22 70 28
  def loc_244 : location_info := LocationInfo file_1 86 2 86 31
  def loc_245 : location_info := LocationInfo file_1 88 2 88 22
  def loc_246 : location_info := LocationInfo file_1 88 9 88 21
  def loc_247 : location_info := LocationInfo file_1 88 9 88 14
  def loc_248 : location_info := LocationInfo file_1 88 9 88 10
  def loc_249 : location_info := LocationInfo file_1 88 9 88 10
  def loc_250 : location_info := LocationInfo file_1 88 13 88 14
  def loc_251 : location_info := LocationInfo file_1 88 13 88 14
  def loc_252 : location_info := LocationInfo file_1 88 16 88 21
  def loc_253 : location_info := LocationInfo file_1 88 16 88 17
  def loc_254 : location_info := LocationInfo file_1 88 16 88 17
  def loc_255 : location_info := LocationInfo file_1 88 20 88 21
  def loc_256 : location_info := LocationInfo file_1 88 20 88 21
  def loc_257 : location_info := LocationInfo file_1 86 10 86 30
  def loc_258 : location_info := LocationInfo file_1 86 11 86 25
  def loc_259 : location_info := LocationInfo file_1 86 27 86 29
  def loc_264 : location_info := LocationInfo file_1 96 2 96 16
  def loc_265 : location_info := LocationInfo file_1 96 9 96 15
  def loc_266 : location_info := LocationInfo file_1 96 9 96 15
  def loc_269 : location_info := LocationInfo file_1 102 2 102 26
  def loc_270 : location_info := LocationInfo file_1 102 9 102 25
  def loc_271 : location_info := LocationInfo file_1 102 9 102 23
  def loc_272 : location_info := LocationInfo file_1 102 9 102 23
  def loc_275 : location_info := LocationInfo file_1 107 2 111 3
  def loc_276 : location_info := LocationInfo file_1 112 2 112 41
  def loc_277 : location_info := LocationInfo file_1 113 2 113 58
  def loc_278 : location_info := LocationInfo file_1 114 2 114 29
  def loc_279 : location_info := LocationInfo file_1 114 9 114 27
  def loc_280 : location_info := LocationInfo file_1 113 24 113 38
  def loc_281 : location_info := LocationInfo file_1 113 26 113 36
  def loc_282 : location_info := LocationInfo file_1 113 33 113 34
  def loc_283 : location_info := LocationInfo file_1 113 44 113 58
  def loc_284 : location_info := LocationInfo file_1 113 46 113 56
  def loc_285 : location_info := LocationInfo file_1 113 53 113 54
  def loc_286 : location_info := LocationInfo file_1 113 5 113 22
  def loc_287 : location_info := LocationInfo file_1 112 9 112 39
  def loc_288 : location_info := LocationInfo file_1 112 9 112 22
  def loc_289 : location_info := LocationInfo file_1 112 9 112 17
  def loc_290 : location_info := LocationInfo file_1 112 10 112 11
  def loc_291 : location_info := LocationInfo file_1 112 15 112 16
  def loc_292 : location_info := LocationInfo file_1 112 21 112 22
  def loc_293 : location_info := LocationInfo file_1 112 26 112 39
  def loc_294 : location_info := LocationInfo file_1 112 26 112 34
  def loc_295 : location_info := LocationInfo file_1 112 27 112 28
  def loc_296 : location_info := LocationInfo file_1 112 32 112 33
  def loc_297 : location_info := LocationInfo file_1 112 38 112 39
  def loc_298 : location_info := LocationInfo file_1 107 23 109 3
  def loc_299 : location_info := LocationInfo file_1 108 4 108 14
  def loc_300 : location_info := LocationInfo file_1 108 11 108 12
  def loc_301 : location_info := LocationInfo file_1 109 9 111 3
  def loc_302 : location_info := LocationInfo file_1 110 4 110 14
  def loc_303 : location_info := LocationInfo file_1 110 11 110 12
  def loc_304 : location_info := LocationInfo file_1 107 6 107 21
  def loc_305 : location_info := LocationInfo file_1 107 6 107 14
  def loc_306 : location_info := LocationInfo file_1 107 7 107 8
  def loc_307 : location_info := LocationInfo file_1 107 12 107 13
  def loc_308 : location_info := LocationInfo file_1 107 18 107 21
  def loc_309 : location_info := LocationInfo file_1 107 18 107 19
  def loc_310 : location_info := LocationInfo file_1 107 20 107 21
  def loc_313 : location_info := LocationInfo file_1 119 2 119 8
  def loc_314 : location_info := LocationInfo file_1 120 2 120 15
  def loc_315 : location_info := LocationInfo file_1 122 2 124 3
  def loc_316 : location_info := LocationInfo file_1 126 2 130 3
  def loc_317 : location_info := LocationInfo file_1 132 2 132 13
  def loc_318 : location_info := LocationInfo file_1 134 2 134 27
  def loc_319 : location_info := LocationInfo file_1 135 2 137 3
  def loc_320 : location_info := LocationInfo file_1 139 2 143 3
  def loc_321 : location_info := LocationInfo file_1 145 2 145 13
  def loc_322 : location_info := LocationInfo file_1 145 9 145 11
  def loc_324 : location_info := LocationInfo file_1 145 10 145 11
  def loc_325 : location_info := LocationInfo file_1 145 10 145 11
  def loc_326 : location_info := LocationInfo file_1 139 8 141 3
  def loc_327 : location_info := LocationInfo file_1 140 4 140 14
  def loc_328 : location_info := LocationInfo file_1 140 11 140 12
  def loc_329 : location_info := LocationInfo file_1 141 9 143 3
  def loc_330 : location_info := LocationInfo file_1 142 4 142 14
  def loc_331 : location_info := LocationInfo file_1 142 11 142 12
  def loc_332 : location_info := LocationInfo file_1 139 5 139 7
  def loc_334 : location_info := LocationInfo file_1 139 6 139 7
  def loc_335 : location_info := LocationInfo file_1 139 6 139 7
  def loc_336 : location_info := LocationInfo file_1 135 7 137 3
  def loc_337 : location_info := LocationInfo file_1 136 4 136 14
  def loc_338 : location_info := LocationInfo file_1 136 11 136 12
  def loc_339 : location_info := LocationInfo file_1 135 2 137 3
  def loc_340 : location_info := LocationInfo file_1 135 5 135 6
  def loc_341 : location_info := LocationInfo file_1 135 5 135 6
  def loc_342 : location_info := LocationInfo file_1 134 12 134 26
  def loc_345 : location_info := LocationInfo file_1 132 9 132 11
  def loc_346 : location_info := LocationInfo file_1 132 9 132 11
  def loc_347 : location_info := LocationInfo file_1 126 8 128 3
  def loc_348 : location_info := LocationInfo file_1 127 4 127 14
  def loc_349 : location_info := LocationInfo file_1 127 11 127 12
  def loc_350 : location_info := LocationInfo file_1 128 9 130 3
  def loc_351 : location_info := LocationInfo file_1 129 4 129 14
  def loc_352 : location_info := LocationInfo file_1 129 11 129 12
  def loc_353 : location_info := LocationInfo file_1 126 5 126 7
  def loc_354 : location_info := LocationInfo file_1 126 5 126 7
  def loc_355 : location_info := LocationInfo file_1 122 9 124 3
  def loc_356 : location_info := LocationInfo file_1 123 4 123 14
  def loc_357 : location_info := LocationInfo file_1 123 11 123 12
  def loc_358 : location_info := LocationInfo file_1 122 2 124 3
  def loc_359 : location_info := LocationInfo file_1 122 5 122 8
  def loc_361 : location_info := LocationInfo file_1 122 6 122 8
  def loc_362 : location_info := LocationInfo file_1 122 6 122 8
  def loc_363 : location_info := LocationInfo file_1 120 12 120 14
  def loc_364 : location_info := LocationInfo file_1 120 13 120 14
  def loc_371 : location_info := LocationInfo file_1 159 2 159 19
  def loc_372 : location_info := LocationInfo file_1 160 2 160 13
  def loc_373 : location_info := LocationInfo file_1 161 2 161 14
  def loc_374 : location_info := LocationInfo file_1 161 9 161 13
  def loc_375 : location_info := LocationInfo file_1 161 9 161 13
  def loc_376 : location_info := LocationInfo file_1 160 2 160 8
  def loc_377 : location_info := LocationInfo file_1 160 2 160 6
  def loc_378 : location_info := LocationInfo file_1 160 11 160 12
  def loc_381 : location_info := LocationInfo file_1 191 4 191 13
  def loc_382 : location_info := LocationInfo file_1 191 11 191 12
  def loc_383 : location_info := LocationInfo file_1 191 11 191 12
  def loc_386 : location_info := LocationInfo file_1 205 2 205 13
  def loc_387 : location_info := LocationInfo file_1 205 9 205 12
  def loc_388 : location_info := LocationInfo file_1 205 9 205 12
  def loc_389 : location_info := LocationInfo file_1 205 9 205 10
  def loc_392 : location_info := LocationInfo file_1 210 2 210 88
  def loc_393 : location_info := LocationInfo file_1 210 9 210 87
  def loc_394 : location_info := LocationInfo file_1 210 66 210 86
  def loc_395 : location_info := LocationInfo file_1 210 67 210 78
  def loc_396 : location_info := LocationInfo file_1 210 68 210 69
  def loc_397 : location_info := LocationInfo file_1 210 72 210 77
  def loc_398 : location_info := LocationInfo file_1 210 81 210 85
  def loc_401 : location_info := LocationInfo file_1 216 2 216 66
  def loc_402 : location_info := LocationInfo file_1 217 2 217 12
  def loc_403 : location_info := LocationInfo file_1 217 9 217 11
  def loc_404 : location_info := LocationInfo file_1 217 9 217 11
  def loc_405 : location_info := LocationInfo file_1 216 22 216 65
  def loc_406 : location_info := LocationInfo file_1 216 22 216 23
  def loc_407 : location_info := LocationInfo file_1 216 26 216 44
  def loc_408 : location_info := LocationInfo file_1 216 43 216 44
  def loc_409 : location_info := LocationInfo file_1 216 47 216 65
  def loc_410 : location_info := LocationInfo file_1 216 64 216 65
  def loc_415 : location_info := LocationInfo file_1 226 2 228 17
  def loc_416 : location_info := LocationInfo file_1 228 17 228 12
  def loc_417 : location_info := LocationInfo file_1 231 2 234 17
  def loc_418 : location_info := LocationInfo file_1 234 17 234 12
  def loc_419 : location_info := LocationInfo file_1 235 2 235 11
  def loc_420 : location_info := LocationInfo file_1 235 9 235 10
  def loc_421 : location_info := LocationInfo file_1 235 9 235 10
  def loc_422 : location_info := LocationInfo file_1 234 15 234 16
  def loc_423 : location_info := LocationInfo file_1 228 15 228 16
  def loc_428 : location_info := LocationInfo file_1 244 2 244 12
  def loc_429 : location_info := LocationInfo file_1 246 2 247 17
  def loc_430 : location_info := LocationInfo file_1 247 17 247 12
  def loc_431 : location_info := LocationInfo file_1 248 2 248 28
  def loc_432 : location_info := LocationInfo file_1 250 2 253 17
  def loc_433 : location_info := LocationInfo file_1 253 17 253 12
  def loc_434 : location_info := LocationInfo file_1 254 2 254 28
  def loc_435 : location_info := LocationInfo file_1 254 2 254 23
  def loc_436 : location_info := LocationInfo file_1 254 2 254 23
  def loc_437 : location_info := LocationInfo file_1 254 24 254 26
  def loc_438 : location_info := LocationInfo file_1 253 15 253 16
  def loc_439 : location_info := LocationInfo file_1 248 2 248 23
  def loc_440 : location_info := LocationInfo file_1 248 2 248 23
  def loc_441 : location_info := LocationInfo file_1 248 24 248 26
  def loc_442 : location_info := LocationInfo file_1 247 15 247 16
  def loc_443 : location_info := LocationInfo file_1 244 10 244 11
  def loc_448 : location_info := LocationInfo file_1 262 2 262 9
  def loc_452 : location_info := LocationInfo file_1 268 2 268 13
  def loc_453 : location_info := LocationInfo file_1 270 2 271 19
  def loc_454 : location_info := LocationInfo file_1 271 19 271 14
  def loc_455 : location_info := LocationInfo file_1 272 2 272 19
  def loc_456 : location_info := LocationInfo file_1 273 2 273 9
  def loc_458 : location_info := LocationInfo file_1 272 2 272 14
  def loc_459 : location_info := LocationInfo file_1 272 2 272 14
  def loc_460 : location_info := LocationInfo file_1 272 15 272 17
  def loc_461 : location_info := LocationInfo file_1 272 16 272 17
  def loc_462 : location_info := LocationInfo file_1 271 17 271 18
  def loc_463 : location_info := LocationInfo file_1 268 10 268 12
  def loc_468 : location_info := LocationInfo file_1 284 2 284 13
  def loc_469 : location_info := LocationInfo file_1 284 14 284 25
  def loc_470 : location_info := LocationInfo file_1 285 2 285 14
  def loc_471 : location_info := LocationInfo file_1 285 2 285 3
  def loc_472 : location_info := LocationInfo file_1 285 2 285 3
  def loc_473 : location_info := LocationInfo file_1 285 2 285 3
  def loc_474 : location_info := LocationInfo file_1 285 4 285 7
  def loc_475 : location_info := LocationInfo file_1 285 5 285 7
  def loc_476 : location_info := LocationInfo file_1 285 9 285 12
  def loc_477 : location_info := LocationInfo file_1 285 10 285 12
  def loc_478 : location_info := LocationInfo file_1 284 23 284 24
  def loc_481 : location_info := LocationInfo file_1 284 11 284 12
  def loc_486 : location_info := LocationInfo file_1 292 2 292 9
  def loc_487 : location_info := LocationInfo file_1 293 2 293 11
  def loc_488 : location_info := LocationInfo file_1 293 9 293 10
  def loc_489 : location_info := LocationInfo file_1 293 9 293 10
  def loc_490 : location_info := LocationInfo file_1 292 2 292 4
  def loc_491 : location_info := LocationInfo file_1 292 3 292 4
  def loc_492 : location_info := LocationInfo file_1 292 3 292 4
  def loc_493 : location_info := LocationInfo file_1 292 7 292 8
  def loc_496 : location_info := LocationInfo file_1 298 2 298 19
  def loc_497 : location_info := LocationInfo file_1 298 2 298 10
  def loc_498 : location_info := LocationInfo file_1 298 2 298 10
  def loc_499 : location_info := LocationInfo file_1 298 11 298 17
  def loc_502 : location_info := LocationInfo file_1 310 2 375 3
  def loc_503 : location_info := LocationInfo file_1 310 13 375 3
  def loc_504 : location_info := LocationInfo file_1 312 2 314 36
  def loc_506 : location_info := LocationInfo file_1 314 4 314 36
  def loc_507 : location_info := LocationInfo file_1 314 36 314 15
  def loc_508 : location_info := LocationInfo file_1 317 2 319 13
  def loc_510 : location_info := LocationInfo file_1 319 4 319 13
  def loc_511 : location_info := LocationInfo file_1 320 4 320 36
  def loc_512 : location_info := LocationInfo file_1 320 36 320 15
  def loc_513 : location_info := LocationInfo file_1 321 2 324 13
  def loc_515 : location_info := LocationInfo file_1 324 4 324 13
  def loc_516 : location_info := LocationInfo file_1 325 4 325 36
  def loc_517 : location_info := LocationInfo file_1 325 36 325 15
  def loc_518 : location_info := LocationInfo file_1 328 2 331 18
  def loc_520 : location_info := LocationInfo file_1 331 4 331 18
  def loc_521 : location_info := LocationInfo file_1 332 4 332 36
  def loc_522 : location_info := LocationInfo file_1 332 36 332 15
  def loc_523 : location_info := LocationInfo file_1 333 2 336 18
  def loc_525 : location_info := LocationInfo file_1 336 4 336 18
  def loc_526 : location_info := LocationInfo file_1 337 4 337 36
  def loc_527 : location_info := LocationInfo file_1 337 36 337 15
  def loc_528 : location_info := LocationInfo file_1 340 2 344 32
  def loc_530 : location_info := LocationInfo file_1 344 4 344 32
  def loc_531 : location_info := LocationInfo file_1 345 4 345 36
  def loc_532 : location_info := LocationInfo file_1 345 36 345 15
  def loc_533 : location_info := LocationInfo file_1 348 2 352 32
  def loc_535 : location_info := LocationInfo file_1 352 4 352 32
  def loc_536 : location_info := LocationInfo file_1 353 4 353 36
  def loc_537 : location_info := LocationInfo file_1 353 36 353 15
  def loc_538 : location_info := LocationInfo file_1 356 2 360 32
  def loc_540 : location_info := LocationInfo file_1 360 4 360 32
  def loc_541 : location_info := LocationInfo file_1 361 4 361 36
  def loc_542 : location_info := LocationInfo file_1 361 36 361 15
  def loc_543 : location_info := LocationInfo file_1 364 2 368 32
  def loc_545 : location_info := LocationInfo file_1 368 4 368 32
  def loc_546 : location_info := LocationInfo file_1 369 4 369 36
  def loc_547 : location_info := LocationInfo file_1 369 36 369 15
  def loc_548 : location_info := LocationInfo file_1 372 2 374 36
  def loc_550 : location_info := LocationInfo file_1 374 4 374 36
  def loc_551 : location_info := LocationInfo file_1 374 36 374 15
  def loc_552 : location_info := LocationInfo file_1 374 31 374 35
  def loc_553 : location_info := LocationInfo file_1 374 32 374 35
  def loc_554 : location_info := LocationInfo file_1 369 31 369 35
  def loc_555 : location_info := LocationInfo file_1 369 32 369 35
  def loc_556 : location_info := LocationInfo file_1 368 30 368 32
  def loc_557 : location_info := LocationInfo file_1 368 4 368 32
  def loc_558 : location_info := LocationInfo file_1 368 8 368 28
  def loc_559 : location_info := LocationInfo file_1 368 8 368 10
  def loc_560 : location_info := LocationInfo file_1 368 8 368 10
  def loc_561 : location_info := LocationInfo file_1 368 14 368 28
  def loc_562 : location_info := LocationInfo file_1 361 31 361 35
  def loc_563 : location_info := LocationInfo file_1 361 32 361 35
  def loc_564 : location_info := LocationInfo file_1 360 30 360 32
  def loc_565 : location_info := LocationInfo file_1 360 4 360 32
  def loc_566 : location_info := LocationInfo file_1 360 8 360 28
  def loc_567 : location_info := LocationInfo file_1 360 8 360 10
  def loc_568 : location_info := LocationInfo file_1 360 8 360 10
  def loc_569 : location_info := LocationInfo file_1 360 14 360 28
  def loc_570 : location_info := LocationInfo file_1 353 31 353 35
  def loc_571 : location_info := LocationInfo file_1 353 32 353 35
  def loc_572 : location_info := LocationInfo file_1 352 30 352 32
  def loc_573 : location_info := LocationInfo file_1 352 4 352 32
  def loc_574 : location_info := LocationInfo file_1 352 8 352 28
  def loc_575 : location_info := LocationInfo file_1 352 8 352 10
  def loc_576 : location_info := LocationInfo file_1 352 8 352 10
  def loc_577 : location_info := LocationInfo file_1 352 14 352 28
  def loc_578 : location_info := LocationInfo file_1 345 31 345 35
  def loc_579 : location_info := LocationInfo file_1 345 32 345 35
  def loc_580 : location_info := LocationInfo file_1 344 30 344 32
  def loc_581 : location_info := LocationInfo file_1 344 4 344 32
  def loc_582 : location_info := LocationInfo file_1 344 8 344 28
  def loc_583 : location_info := LocationInfo file_1 344 8 344 10
  def loc_584 : location_info := LocationInfo file_1 344 8 344 10
  def loc_585 : location_info := LocationInfo file_1 344 14 344 28
  def loc_586 : location_info := LocationInfo file_1 337 31 337 35
  def loc_587 : location_info := LocationInfo file_1 337 32 337 35
  def loc_588 : location_info := LocationInfo file_1 336 16 336 18
  def loc_589 : location_info := LocationInfo file_1 336 4 336 18
  def loc_590 : location_info := LocationInfo file_1 336 8 336 14
  def loc_591 : location_info := LocationInfo file_1 336 8 336 9
  def loc_592 : location_info := LocationInfo file_1 336 8 336 9
  def loc_593 : location_info := LocationInfo file_1 336 13 336 14
  def loc_594 : location_info := LocationInfo file_1 332 31 332 35
  def loc_595 : location_info := LocationInfo file_1 332 32 332 35
  def loc_596 : location_info := LocationInfo file_1 331 16 331 18
  def loc_597 : location_info := LocationInfo file_1 331 4 331 18
  def loc_598 : location_info := LocationInfo file_1 331 8 331 14
  def loc_599 : location_info := LocationInfo file_1 331 8 331 9
  def loc_600 : location_info := LocationInfo file_1 331 13 331 14
  def loc_601 : location_info := LocationInfo file_1 325 31 325 35
  def loc_602 : location_info := LocationInfo file_1 325 32 325 35
  def loc_603 : location_info := LocationInfo file_1 324 11 324 13
  def loc_604 : location_info := LocationInfo file_1 324 4 324 13
  def loc_605 : location_info := LocationInfo file_1 324 8 324 9
  def loc_606 : location_info := LocationInfo file_1 324 8 324 9
  def loc_607 : location_info := LocationInfo file_1 320 31 320 35
  def loc_608 : location_info := LocationInfo file_1 320 32 320 35
  def loc_609 : location_info := LocationInfo file_1 319 11 319 13
  def loc_610 : location_info := LocationInfo file_1 319 4 319 13
  def loc_611 : location_info := LocationInfo file_1 319 8 319 9
  def loc_612 : location_info := LocationInfo file_1 314 31 314 35
  def loc_613 : location_info := LocationInfo file_1 314 32 314 35
  def loc_614 : location_info := LocationInfo file_1 310 10 310 11
  def loc_615 : location_info := LocationInfo file_1 310 10 310 11

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [test]. -/
  def struct_test : struct_layout := {
    sl_members := [
      (some "a", it_layout i32)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [node]. -/
  def struct_node : struct_layout := {
    sl_members := [
      (some "key", it_layout i32),
      (none, Layout 4 0),
      (some "a", mk_array_layout void* 2)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [test2]. -/
  def struct_test2 : struct_layout := {
    sl_members := [
      (some "a", it_layout i32),
      (none, Layout 4 0),
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [copy_alloc_id]. -/
  def impl_copy_alloc_id : function := {
    f_args := [
      ("to", it_layout uintptr_t),
      ("from", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (CopyAllocId (IntOp uintptr_t) (LocInfoE loc_5 (use{IntOp uintptr_t} (LocInfoE loc_6 ("to")))) (LocInfoE loc_7 (use{PtrOp} (LocInfoE loc_8 ("from"))))))
      ]> ∅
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
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_15 ;
        if{IntOp i32, none}: LocInfoE loc_15 (i2v 1 i32)
        then
        locinfo: loc_11 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (i2v 0 i32))
      ]> ∅)))
    )
  }

  /- Definition of function [test1]. -/
  def impl_test1 : function := {
    f_args := [
    ],
    f_local_vars := [
      ("i", it_layout i32),
      ("c", it_layout u8),
      ("s", it_layout i16),
      ("ll", it_layout i64),
      ("l", it_layout i64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "ll" <-{ IntOp i64 }
          LocInfoE loc_122 (UnOp (CastOp <| IntOp i64) (IntOp i32) (LocInfoE loc_122 (i2v 0 i32))) ;
        "l" <-{ IntOp i64 }
          LocInfoE loc_119 (UnOp (CastOp <| IntOp i64) (IntOp i32) (LocInfoE loc_119 (i2v 0 i32))) ;
        "i" <-{ IntOp i32 } LocInfoE loc_116 (i2v 0 i32) ;
        "s" <-{ IntOp i16 }
          LocInfoE loc_113 (UnOp (CastOp <| IntOp i16) (IntOp i32) (LocInfoE loc_113 (i2v 0 i32))) ;
        "c" <-{ IntOp u8 }
          LocInfoE loc_110 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_110 (i2v 0 i32))) ;
        locinfo: loc_105 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_105 ((LocInfoE loc_106 (use{IntOp i64} (LocInfoE loc_107 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_108 (use{IntOp i64} (LocInfoE loc_109 ("l")))))
        then
        locinfo: loc_102 ;
          Goto "#29"
        else
        locinfo: loc_97 ;
          Goto "#30"
      ]> (
      <[ "#1" :=
        locinfo: loc_97 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_97 ((LocInfoE loc_98 (use{IntOp i64} (LocInfoE loc_99 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_100 (use{IntOp i64} (LocInfoE loc_101 ("l")))))
        then
        locinfo: loc_94 ;
          Goto "#27"
        else
        locinfo: loc_89 ;
          Goto "#28"
      ]> (
      <[ "#10" :=
        locinfo: loc_33 ;
        Return (VOID)
      ]> (
      <[ "#11" :=
        locinfo: loc_35 ;
        Return (VOID)
      ]> (
      <[ "#12" :=
        locinfo: loc_33 ;
        Goto "#10"
      ]> (
      <[ "#13" :=
        locinfo: loc_42 ;
        Return (VOID)
      ]> (
      <[ "#14" :=
        locinfo: loc_38 ;
        Goto "#9"
      ]> (
      <[ "#15" :=
        locinfo: loc_49 ;
        Return (VOID)
      ]> (
      <[ "#16" :=
        locinfo: loc_45 ;
        Goto "#8"
      ]> (
      <[ "#17" :=
        locinfo: loc_56 ;
        Return (VOID)
      ]> (
      <[ "#18" :=
        locinfo: loc_52 ;
        Goto "#7"
      ]> (
      <[ "#19" :=
        locinfo: loc_63 ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_89 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_89 ((LocInfoE loc_90 (use{IntOp i64} (LocInfoE loc_91 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_92 (UnOp (CastOp <| IntOp i64) (IntOp i32) (LocInfoE loc_92 (use{IntOp i32} (LocInfoE loc_93 ("i")))))))
        then
        locinfo: loc_86 ;
          Goto "#25"
        else
        locinfo: loc_81 ;
          Goto "#26"
      ]> (
      <[ "#20" :=
        locinfo: loc_59 ;
        Goto "#6"
      ]> (
      <[ "#21" :=
        locinfo: loc_70 ;
        Return (VOID)
      ]> (
      <[ "#22" :=
        locinfo: loc_66 ;
        Goto "#5"
      ]> (
      <[ "#23" :=
        locinfo: loc_78 ;
        Return (VOID)
      ]> (
      <[ "#24" :=
        locinfo: loc_73 ;
        Goto "#4"
      ]> (
      <[ "#25" :=
        locinfo: loc_86 ;
        Return (VOID)
      ]> (
      <[ "#26" :=
        locinfo: loc_81 ;
        Goto "#3"
      ]> (
      <[ "#27" :=
        locinfo: loc_94 ;
        Return (VOID)
      ]> (
      <[ "#28" :=
        locinfo: loc_89 ;
        Goto "#2"
      ]> (
      <[ "#29" :=
        locinfo: loc_102 ;
        Return (VOID)
      ]> (
      <[ "#3" :=
        locinfo: loc_81 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp i64} (LocInfoE loc_83 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_84 (UnOp (CastOp <| IntOp i64) (IntOp i16) (LocInfoE loc_84 (use{IntOp i16} (LocInfoE loc_85 ("s")))))))
        then
        locinfo: loc_78 ;
          Goto "#23"
        else
        locinfo: loc_73 ;
          Goto "#24"
      ]> (
      <[ "#30" :=
        locinfo: loc_97 ;
        Goto "#1"
      ]> (
      <[ "#4" :=
        locinfo: loc_73 ;
        if{IntOp i32, some "#5"}: LocInfoE loc_73 ((LocInfoE loc_74 (use{IntOp i64} (LocInfoE loc_75 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_76 (UnOp (CastOp <| IntOp i64) (IntOp u8) (LocInfoE loc_76 (use{IntOp u8} (LocInfoE loc_77 ("c")))))))
        then
        locinfo: loc_70 ;
          Goto "#21"
        else
        locinfo: loc_66 ;
          Goto "#22"
      ]> (
      <[ "#5" :=
        locinfo: loc_66 ;
        if{IntOp i32, some "#6"}: LocInfoE loc_66 ((UnOp (CastOp <| IntOp i64) (IntOp i32) (i2v 0 i32)) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_68 (use{IntOp i64} (LocInfoE loc_69 ("ll")))))
        then
        locinfo: loc_63 ;
          Goto "#19"
        else
        locinfo: loc_59 ;
          Goto "#20"
      ]> (
      <[ "#6" :=
        locinfo: loc_59 ;
        if{IntOp i32, some "#7"}: LocInfoE loc_59 ((UnOp (CastOp <| IntOp i64) (IntOp i32) (i2v 0 i32)) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_61 (use{IntOp i64} (LocInfoE loc_62 ("l")))))
        then
        locinfo: loc_56 ;
          Goto "#17"
        else
        locinfo: loc_52 ;
          Goto "#18"
      ]> (
      <[ "#7" :=
        locinfo: loc_52 ;
        if{IntOp i32, some "#8"}: LocInfoE loc_52 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_54 (use{IntOp i32} (LocInfoE loc_55 ("i")))))
        then
        locinfo: loc_49 ;
          Goto "#15"
        else
        locinfo: loc_45 ;
          Goto "#16"
      ]> (
      <[ "#8" :=
        locinfo: loc_45 ;
        if{IntOp i32, some "#9"}: LocInfoE loc_45 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_47 (UnOp (CastOp <| IntOp i32) (IntOp i16) (LocInfoE loc_47 (use{IntOp i16} (LocInfoE loc_48 ("s")))))))
        then
        locinfo: loc_42 ;
          Goto "#13"
        else
        locinfo: loc_38 ;
          Goto "#14"
      ]> (
      <[ "#9" :=
        locinfo: loc_38 ;
        if{IntOp i32, some "#10"}: LocInfoE loc_38 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_40 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_40 (use{IntOp u8} (LocInfoE loc_41 ("c")))))))
        then
        locinfo: loc_35 ;
          Goto "#11"
        else
        locinfo: loc_33 ;
          Goto "#12"
      ]> ∅))))))))))))))))))))))))))))))
    )
  }

  /- Definition of function [return1]. -/
  def impl_return1 : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_127 ;
        Return (LocInfoE loc_128 (i2v 1 i32))
      ]> ∅
    )
  }

  /- Definition of function [test_ternary]. -/
  def impl_test_ternary (global_return1 global_unreachable : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("local", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "local" <-{ IntOp i32 } LocInfoE loc_160 (i2v 0 i32) ;
        locinfo: loc_132 ;
        assert{IntOp i32}: (LocInfoE loc_154 ((LocInfoE loc_155 (IfE
        (IntOp i32)
        (LocInfoE loc_156 (i2v 2 i32))
        (LocInfoE loc_157 (i2v 3 i32))
        (LocInfoE loc_158 (i2v 2 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_159 (i2v 3 i32)))) ;
        locinfo: loc_133 ;
        assert{IntOp i32}: (LocInfoE loc_134 ((LocInfoE loc_135 (IfE
        (IntOp i32)
        (LocInfoE loc_136 ((LocInfoE loc_137 (&(LocInfoE loc_138 ("local")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_139 (NULL))))
        (LocInfoE loc_140 ((LocInfoE loc_141 (IfE
        (IntOp i32)
        (LocInfoE loc_142 (Call (LocInfoE loc_144 (global_return1)) [  ]))
        (LocInfoE loc_145 (Call (LocInfoE loc_147 (global_return1)) [  ]))
        (LocInfoE loc_148 (Call (LocInfoE loc_150 (global_unreachable)) [  ])))) +{IntOp i32, IntOp i32} (LocInfoE loc_151 (i2v 3 i32))))
        (LocInfoE loc_152 (i2v 2 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_153 (i2v 4 i32)))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_assume]. -/
  def impl_test_assume (global_safe_exit : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_165 ;
        expr: (LocInfoE loc_170 (IfE
        (IntOp i32)
        (LocInfoE loc_171 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_173 (i2v 0 i32))))
        (LocInfoE loc_174 ((LocInfoE loc_175 (Call (LocInfoE loc_177 (global_safe_exit)) [  ])) ,{IntOp i32, IntOp i32} (LocInfoE loc_178 (i2v 0 i32))))
        (LocInfoE loc_179 (i2v 0 i32)))) ;
        locinfo: loc_166 ;
        assert{IntOp i32}: (LocInfoE loc_167 ((LocInfoE loc_168 (i2v 1 i32)) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_169 (i2v 2 i32)))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_bits]. -/
  def impl_test_bits : function := {
    f_args := [
    ],
    f_local_vars := [
      ("selecting_bits", it_layout u32),
      ("mask", it_layout u32),
      ("clearing_bits", it_layout u32),
      ("setting_bits", it_layout u32),
      ("a", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "mask" <-{ IntOp u32 }
          LocInfoE loc_239 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_239 (i2v 240 i32))) ;
        "a" <-{ IntOp u32 }
          LocInfoE loc_236 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_236 (i2v 305419896 i32))) ;
        "setting_bits" <-{ IntOp u32 }
          LocInfoE loc_229 ((LocInfoE loc_230 (use{IntOp u32} (LocInfoE loc_231 ("a")))) |{IntOp u32, IntOp u32} (LocInfoE loc_232 (use{IntOp u32} (LocInfoE loc_233 ("mask"))))) ;
        "selecting_bits" <-{ IntOp u32 }
          LocInfoE loc_222 ((LocInfoE loc_223 (use{IntOp u32} (LocInfoE loc_224 ("a")))) &{IntOp u32, IntOp u32} (LocInfoE loc_225 (use{IntOp u32} (LocInfoE loc_226 ("mask"))))) ;
        "clearing_bits" <-{ IntOp u32 }
          LocInfoE loc_214 ((LocInfoE loc_215 (use{IntOp u32} (LocInfoE loc_216 ("a")))) &{IntOp u32, IntOp u32} (LocInfoE loc_217 (UnOp NotIntOp (IntOp u32) (LocInfoE loc_218 (use{IntOp u32} (LocInfoE loc_219 ("mask"))))))) ;
        locinfo: loc_187 ;
        assert{IntOp i32}: (LocInfoE loc_210 ((LocInfoE loc_211 (use{IntOp u32} (LocInfoE loc_212 ("setting_bits")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_213 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_213 (i2v 305420024 i32)))))) ;
        locinfo: loc_188 ;
        assert{IntOp i32}: (LocInfoE loc_206 ((LocInfoE loc_207 (use{IntOp u32} (LocInfoE loc_208 ("selecting_bits")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_209 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_209 (i2v 112 i32)))))) ;
        locinfo: loc_189 ;
        assert{IntOp i32}: (LocInfoE loc_202 ((LocInfoE loc_203 (use{IntOp u32} (LocInfoE loc_204 ("clearing_bits")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_205 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_205 (i2v 305419784 i32)))))) ;
        locinfo: loc_190 ;
        assert{IntOp i32}: (LocInfoE loc_197 ((LocInfoE loc_198 (UnOp NotIntOp (IntOp i32) (LocInfoE loc_199 (UnOp NegOp (IntOp i32) (LocInfoE loc_200 (i2v 2 i32)))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_201 (i2v 1 i32)))) ;
        locinfo: loc_191 ;
        assert{IntOp i32}: (LocInfoE loc_192 ((LocInfoE loc_193 (UnOp NotIntOp (IntOp i32) (LocInfoE loc_194 (i2v 0 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_195 (UnOp NegOp (IntOp i32) (LocInfoE loc_196 (i2v 1 i32)))))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_comma]. -/
  def impl_test_comma : function := {
    f_args := [
    ],
    f_local_vars := [
      ("x", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 }
          LocInfoE loc_257 ((LocInfoE loc_258 (NULL)) ,{PtrOp, IntOp i32} (LocInfoE loc_259 (i2v 42 i32))) ;
        locinfo: loc_245 ;
        Return (LocInfoE loc_246 ((LocInfoE loc_247 ((LocInfoE loc_248 (use{IntOp i32} (LocInfoE loc_249 ("x")))) +{IntOp i32, IntOp i32} (LocInfoE loc_250 (use{IntOp i32} (LocInfoE loc_251 ("x")))))) ,{IntOp i32, IntOp i32} (LocInfoE loc_252 ((LocInfoE loc_253 (use{IntOp i32} (LocInfoE loc_254 ("x")))) -{IntOp i32, IntOp i32} (LocInfoE loc_255 (use{IntOp i32} (LocInfoE loc_256 ("x"))))))))
      ]> ∅
    )
  }

  /- Definition of function [inline_global1]. -/
  def impl_inline_global1 (global_global : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_264 ;
        Return (LocInfoE loc_265 (use{IntOp i32} (LocInfoE loc_266 (global_global))))
      ]> ∅
    )
  }

  /- Definition of function [inline_global2]. -/
  def impl_inline_global2 (global_inline_global1 : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_269 ;
        Return (LocInfoE loc_270 (Call (LocInfoE loc_272 (global_inline_global1)) [  ]))
      ]> ∅
    )
  }

  /- Definition of function [test_logical]. -/
  def impl_test_logical : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_304 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_304 ((LocInfoE loc_305 ((LocInfoE loc_306 (i2v 1 i32)) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_307 (i2v 2 i32)))) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_308 ((LocInfoE loc_309 (i2v 0 i32)) /{IntOp i32, IntOp i32} (LocInfoE loc_310 (i2v 0 i32)))))
        then
        locinfo: loc_299 ;
          Goto "#5"
        else
        locinfo: loc_302 ;
          Goto "#6"
      ]> (
      <[ "#1" :=
        locinfo: loc_276 ;
        assert{IntOp i32}: (LocInfoE loc_287 ((LocInfoE loc_288 ((LocInfoE loc_289 ((LocInfoE loc_290 (i2v 1 i32)) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_291 (i2v 2 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_292 (i2v 1 i32)))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_293 ((LocInfoE loc_294 ((LocInfoE loc_295 (i2v 2 i32)) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_296 (i2v 0 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_297 (i2v 1 i32)))))) ;
        locinfo: loc_286 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_286 (i2v (max_int i32) i32)
        then
        locinfo: loc_281 ;
          Goto "#3"
        else
        locinfo: loc_284 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_278 ;
        assert{IntOp u32}: (LocInfoE loc_279 (i2v (max_int u32) u32)) ;
        Return (VOID)
      ]> (
      <[ "#3" :=
        locinfo: loc_281 ;
        assert{IntOp i32}: (LocInfoE loc_282 (i2v 1 i32)) ;
        locinfo: loc_278 ;
        Goto "#2"
      ]> (
      <[ "#4" :=
        locinfo: loc_284 ;
        assert{IntOp i32}: (LocInfoE loc_285 (i2v 0 i32)) ;
        locinfo: loc_278 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_299 ;
        assert{IntOp i32}: (LocInfoE loc_300 (i2v 1 i32)) ;
        locinfo: loc_276 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_302 ;
        assert{IntOp i32}: (LocInfoE loc_303 (i2v 0 i32)) ;
        locinfo: loc_276 ;
        Goto "#1"
      ]> ∅))))))
    )
  }

  /- Definition of function [test_not_ptr]. -/
  def impl_test_not_ptr : function := {
    f_args := [
    ],
    f_local_vars := [
      ("i", it_layout i32),
      ("p", void*),
      ("pi", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "pi" <-{ PtrOp } LocInfoE loc_363 (&(LocInfoE loc_364 ("i"))) ;
        locinfo: loc_359 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_359 ((UnOp (CastOp <| PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_361 (use{PtrOp} (LocInfoE loc_362 ("pi")))))
        then
        locinfo: loc_356 ;
          Goto "#11"
        else
        locinfo: loc_353 ;
          Goto "#12"
      ]> (
      <[ "#1" :=
        locinfo: loc_353 ;
        if{PtrOp, some "#2"}: LocInfoE loc_353 (use{PtrOp} (LocInfoE loc_354 ("pi")))
        then
        locinfo: loc_348 ;
          Goto "#9"
        else
        locinfo: loc_351 ;
          Goto "#10"
      ]> (
      <[ "#10" :=
        locinfo: loc_351 ;
        assert{IntOp i32}: (LocInfoE loc_352 (i2v 0 i32)) ;
        locinfo: loc_317 ;
        Goto "#2"
      ]> (
      <[ "#11" :=
        locinfo: loc_356 ;
        assert{IntOp i32}: (LocInfoE loc_357 (i2v 0 i32)) ;
        locinfo: loc_353 ;
        Goto "#1"
      ]> (
      <[ "#12" :=
        locinfo: loc_353 ;
        Goto "#1"
      ]> (
      <[ "#2" :=
        locinfo: loc_317 ;
        assert{PtrOp}: (LocInfoE loc_345 (use{PtrOp} (LocInfoE loc_346 ("pi")))) ;
        "p" <-{ PtrOp } LocInfoE loc_342 (NULL) ;
        locinfo: loc_340 ;
        if{PtrOp, some "#3"}: LocInfoE loc_340 (use{PtrOp} (LocInfoE loc_341 ("p")))
        then
        locinfo: loc_337 ;
          Goto "#7"
        else
        locinfo: loc_332 ;
          Goto "#8"
      ]> (
      <[ "#3" :=
        locinfo: loc_332 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_332 ((UnOp (CastOp <| PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_334 (use{PtrOp} (LocInfoE loc_335 ("p")))))
        then
        locinfo: loc_327 ;
          Goto "#5"
        else
        locinfo: loc_330 ;
          Goto "#6"
      ]> (
      <[ "#4" :=
        locinfo: loc_321 ;
        assert{IntOp i32}: (LocInfoE loc_322 ((UnOp (CastOp <| PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_324 (use{PtrOp} (LocInfoE loc_325 ("p")))))) ;
        Return (VOID)
      ]> (
      <[ "#5" :=
        locinfo: loc_327 ;
        assert{IntOp i32}: (LocInfoE loc_328 (i2v 1 i32)) ;
        locinfo: loc_321 ;
        Goto "#4"
      ]> (
      <[ "#6" :=
        locinfo: loc_330 ;
        assert{IntOp i32}: (LocInfoE loc_331 (i2v 0 i32)) ;
        locinfo: loc_321 ;
        Goto "#4"
      ]> (
      <[ "#7" :=
        locinfo: loc_337 ;
        assert{IntOp i32}: (LocInfoE loc_338 (i2v 0 i32)) ;
        locinfo: loc_332 ;
        Goto "#3"
      ]> (
      <[ "#8" :=
        locinfo: loc_332 ;
        Goto "#3"
      ]> (
      <[ "#9" :=
        locinfo: loc_348 ;
        assert{IntOp i32}: (LocInfoE loc_349 (i2v 1 i32)) ;
        locinfo: loc_317 ;
        Goto "#2"
      ]> ∅))))))))))))
    )
  }

  /- Definition of function [main]. -/
  def impl_main : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        Return (i2v 0 i32)
      ]> ∅
    )
  }

  /- Definition of function [test_struct_return]. -/
  def impl_test_struct_return : function := {
    f_args := [
    ],
    f_local_vars := [
      ("test", layout_of struct_test)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_372 ;
        LocInfoE loc_376 ((LocInfoE loc_377 ("test")) at{struct_test} "a") <-{ IntOp i32 }
          LocInfoE loc_378 (i2v 1 i32) ;
        locinfo: loc_373 ;
        Return (LocInfoE loc_374 (use{StructOp struct_test ([ IntOp i32 ])} (LocInfoE loc_375 ("test"))))
      ]> ∅
    )
  }

  /- Definition of function [test_fn_params]. -/
  def impl_test_fn_params : function := {
    f_args := [
      ("f", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_381 ;
        Return (LocInfoE loc_382 (use{PtrOp} (LocInfoE loc_383 ("f"))))
      ]> ∅
    )
  }

  /- Definition of function [test_struct2]. -/
  def impl_test_struct2 : function := {
    f_args := [
      ("s", layout_of struct_test2)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_386 ;
        Return (LocInfoE loc_387 (use{IntOp i32} (LocInfoE loc_388 ((LocInfoE loc_389 ("s")) at{struct_test2} "a"))))
      ]> ∅
    )
  }

  /- Definition of function [test_reduce]. -/
  def impl_test_reduce : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_392 ;
        Return (LocInfoE loc_393 (AnnotExpr 1 ReduceAnnot (LocInfoE loc_394 ((LocInfoE loc_395 ((LocInfoE loc_396 (i2v 1 i32)) |{IntOp i32, IntOp i32} (LocInfoE loc_397 (i2v 4080 i32)))) &{IntOp i32, IntOp i32} (LocInfoE loc_398 (i2v 255 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [test_conditional_annot]. -/
  def impl_test_conditional_annot : function := {
    f_args := [
    ],
    f_local_vars := [
      ("i2", it_layout u16)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i2" <-{ IntOp u16 }
          LocInfoE loc_405 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_405 (IfE
          (IntOp i32) (LocInfoE loc_406 (i2v 0 i32))
          (LocInfoE loc_407 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_407 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_408 (i2v 0 i32))))))
          (LocInfoE loc_409 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_409 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_410 (i2v 0 i32))))))))) ;
        locinfo: loc_402 ;
        Return (LocInfoE loc_403 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_403 (use{IntOp u16} (LocInfoE loc_404 ("i2"))))))
      ]> ∅
    )
  }

  /- Definition of function [test_rc_assert]. -/
  def impl_test_rc_assert : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_415 ;
        annot: (AssertAnnot "1") ;
        expr: (LocInfoE loc_423 (i2v 0 i32)) ;
        locinfo: loc_417 ;
        annot: (AssertAnnot "0") ;
        expr: (LocInfoE loc_422 (i2v 0 i32)) ;
        locinfo: loc_419 ;
        Return (LocInfoE loc_420 (use{IntOp i32} (LocInfoE loc_421 ("i"))))
      ]> ∅
    )
  }

  /- Definition of function [test_manual_exist_arg]. -/
  def impl_test_manual_exist_arg : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_manual_exist_arg_client]. -/
  def impl_test_manual_exist_arg_client (global_test_manual_exist_arg : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("x", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 } LocInfoE loc_443 (i2v 8 i32) ;
        locinfo: loc_429 ;
        annot: (AssertAnnot "1") ;
        expr: (LocInfoE loc_442 (i2v 0 i32)) ;
        locinfo: loc_431 ;
        expr: (LocInfoE loc_431 (Call (LocInfoE loc_440 (global_test_manual_exist_arg)) [ LocInfoE loc_441 (i2v 20 i32) ])) ;
        locinfo: loc_432 ;
        annot: (AssertAnnot "0") ;
        expr: (LocInfoE loc_438 (i2v 0 i32)) ;
        locinfo: loc_434 ;
        expr: (LocInfoE loc_434 (Call (LocInfoE loc_436 (global_test_manual_exist_arg)) [ LocInfoE loc_437 (i2v 40 i32) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [context_noop]. -/
  def impl_context_noop : function := {
    f_args := [
      ("a", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_448 ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [context_caller]. -/
  def impl_context_caller (global_context_noop : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("n", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "n" <-{ IntOp i32 } LocInfoE loc_463 (i2v 42 i32) ;
        locinfo: loc_453 ;
        annot: (AssertAnnot "0") ;
        expr: (LocInfoE loc_462 (i2v 0 i32)) ;
        locinfo: loc_455 ;
        expr: (LocInfoE loc_455 (Call (LocInfoE loc_459 (global_context_noop)) [ LocInfoE loc_460 (&(LocInfoE loc_461 ("n"))) ])) ;
        locinfo: loc_456 ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_hof]. -/
  def impl_test_hof : function := {
    f_args := [
      ("f", void*)
    ],
    f_local_vars := [
      ("n1", it_layout i32),
      ("n2", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "n1" <-{ IntOp i32 } LocInfoE loc_481 (i2v 0 i32) ;
        "n2" <-{ IntOp i32 } LocInfoE loc_478 (i2v 0 i32) ;
        locinfo: loc_470 ;
        expr: (LocInfoE loc_470 (Call (LocInfoE loc_472 (use{PtrOp} (LocInfoE loc_473 ("f")))) [ LocInfoE loc_474 (&(LocInfoE loc_475 ("n1"))) ,
        LocInfoE loc_476 (&(LocInfoE loc_477 ("n2"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_f]. -/
  def impl_test_f : function := {
    f_args := [
      ("x", void*),
      ("y", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_486 ;
        LocInfoE loc_491 (!{PtrOp} (LocInfoE loc_492 ("x"))) <-{ IntOp i32 }
          LocInfoE loc_493 (i2v 1 i32) ;
        locinfo: loc_487 ;
        Return (LocInfoE loc_488 (use{PtrOp} (LocInfoE loc_489 ("x"))))
      ]> ∅
    )
  }

  /- Definition of function [test_hof_client]. -/
  def impl_test_hof_client (global_test_f global_test_hof : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_496 ;
        expr: (LocInfoE loc_496 (Call (LocInfoE loc_498 (global_test_hof)) [ LocInfoE loc_499 (global_test_f) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_case_printing]. -/
  def impl_test_case_printing : function := {
    f_args := [
      ("n", it_layout i32),
      ("m", it_layout i32),
      ("p1", void*),
      ("p2", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_502 ;
        Switch i32
          (LocInfoE loc_614 (use{IntOp i32} (LocInfoE loc_615 ("n"))))
          (
            <[ 1 := 0 ]> (
            <[ 2 := 1 ]> (
            <[ 3 := 2 ]> (
            <[ 4 := 3 ]> (
            <[ 5 := 4 ]> (
            <[ 6 := 5 ]> (
            <[ 7 := 6 ]> (
            <[ 8 := 7 ]> (
            <[ 9 := 8 ]> ∅))))))))
          )
          (
            (locinfo: loc_504 ;
            Goto "#2") ::
            (locinfo: loc_508 ;
            Goto "#3") ::
            (locinfo: loc_513 ;
            Goto "#4") ::
            (locinfo: loc_518 ;
            Goto "#5") ::
            (locinfo: loc_523 ;
            Goto "#7") ::
            (locinfo: loc_528 ;
            Goto "#9") ::
            (locinfo: loc_533 ;
            Goto "#11") ::
            (locinfo: loc_538 ;
            Goto "#13") ::
            (locinfo: loc_543 ;
            Goto "#15") :: []
          )
          (locinfo: loc_548 ;
          Goto "#17")
      ]> (
      <[ "#1" :=
        Return (VOID)
      ]> (
      <[ "#10" :=
        locinfo: loc_521 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_594 (&(LocInfoE loc_595 ("n")))) ;
        locinfo: loc_523 ;
        Goto "#7"
      ]> (
      <[ "#11" :=
        locinfo: loc_574 ;
        if{IntOp i32, some "#16"}: LocInfoE loc_574 ((LocInfoE loc_575 (use{PtrOp} (LocInfoE loc_576 ("p1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_577 (NULL)))
        then
        locinfo: loc_536 ;
          Goto "#26"
        else
        locinfo: loc_536 ;
          Goto "#27"
      ]> (
      <[ "#12" :=
        locinfo: loc_526 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_586 (&(LocInfoE loc_587 ("n")))) ;
        locinfo: loc_528 ;
        Goto "#9"
      ]> (
      <[ "#13" :=
        locinfo: loc_566 ;
        if{IntOp i32, some "#18"}: LocInfoE loc_566 ((LocInfoE loc_567 (use{PtrOp} (LocInfoE loc_568 ("p2")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_569 (NULL)))
        then
        locinfo: loc_541 ;
          Goto "#24"
        else
        locinfo: loc_541 ;
          Goto "#25"
      ]> (
      <[ "#14" :=
        locinfo: loc_531 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_578 (&(LocInfoE loc_579 ("n")))) ;
        locinfo: loc_533 ;
        Goto "#11"
      ]> (
      <[ "#15" :=
        locinfo: loc_558 ;
        if{IntOp i32, some "#20"}: LocInfoE loc_558 ((LocInfoE loc_559 (use{PtrOp} (LocInfoE loc_560 ("p2")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_561 (NULL)))
        then
        locinfo: loc_546 ;
          Goto "#22"
        else
        locinfo: loc_546 ;
          Goto "#23"
      ]> (
      <[ "#16" :=
        locinfo: loc_536 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_570 (&(LocInfoE loc_571 ("n")))) ;
        locinfo: loc_538 ;
        Goto "#13"
      ]> (
      <[ "#17" :=
        locinfo: loc_550 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_552 (&(LocInfoE loc_553 ("n")))) ;
        Goto "#1"
      ]> (
      <[ "#18" :=
        locinfo: loc_541 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_562 (&(LocInfoE loc_563 ("n")))) ;
        locinfo: loc_543 ;
        Goto "#15"
      ]> (
      <[ "#19" :=
        Goto "#1"
      ]> (
      <[ "#2" :=
        locinfo: loc_506 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_612 (&(LocInfoE loc_613 ("n")))) ;
        locinfo: loc_508 ;
        Goto "#3"
      ]> (
      <[ "#20" :=
        locinfo: loc_546 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_554 (&(LocInfoE loc_555 ("n")))) ;
        locinfo: loc_548 ;
        Goto "#17"
      ]> (
      <[ "#22" :=
        locinfo: loc_546 ;
        Goto "#20"
      ]> (
      <[ "#23" :=
        locinfo: loc_546 ;
        Goto "#20"
      ]> (
      <[ "#24" :=
        locinfo: loc_541 ;
        Goto "#18"
      ]> (
      <[ "#25" :=
        locinfo: loc_541 ;
        Goto "#18"
      ]> (
      <[ "#26" :=
        locinfo: loc_536 ;
        Goto "#16"
      ]> (
      <[ "#27" :=
        locinfo: loc_536 ;
        Goto "#16"
      ]> (
      <[ "#28" :=
        locinfo: loc_531 ;
        Goto "#14"
      ]> (
      <[ "#29" :=
        locinfo: loc_531 ;
        Goto "#14"
      ]> (
      <[ "#3" :=
        locinfo: loc_611 ;
        if{IntOp i32, some "#6"}: LocInfoE loc_611 (i2v 1 i32)
        then
        locinfo: loc_511 ;
          Goto "#36"
        else
        locinfo: loc_511 ;
          Goto "#37"
      ]> (
      <[ "#30" :=
        locinfo: loc_526 ;
        Goto "#12"
      ]> (
      <[ "#31" :=
        locinfo: loc_526 ;
        Goto "#12"
      ]> (
      <[ "#32" :=
        locinfo: loc_521 ;
        Goto "#10"
      ]> (
      <[ "#33" :=
        locinfo: loc_521 ;
        Goto "#10"
      ]> (
      <[ "#34" :=
        locinfo: loc_516 ;
        Goto "#8"
      ]> (
      <[ "#35" :=
        locinfo: loc_516 ;
        Goto "#8"
      ]> (
      <[ "#36" :=
        locinfo: loc_511 ;
        Goto "#6"
      ]> (
      <[ "#37" :=
        locinfo: loc_511 ;
        Goto "#6"
      ]> (
      <[ "#4" :=
        locinfo: loc_605 ;
        if{IntOp i32, some "#8"}: LocInfoE loc_605 (use{IntOp i32} (LocInfoE loc_606 ("m")))
        then
        locinfo: loc_516 ;
          Goto "#34"
        else
        locinfo: loc_516 ;
          Goto "#35"
      ]> (
      <[ "#5" :=
        locinfo: loc_598 ;
        if{IntOp i32, some "#10"}: LocInfoE loc_598 ((LocInfoE loc_599 (i2v 1 i32)) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_600 (i2v 1 i32)))
        then
        locinfo: loc_521 ;
          Goto "#32"
        else
        locinfo: loc_521 ;
          Goto "#33"
      ]> (
      <[ "#6" :=
        locinfo: loc_511 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_607 (&(LocInfoE loc_608 ("n")))) ;
        locinfo: loc_513 ;
        Goto "#4"
      ]> (
      <[ "#7" :=
        locinfo: loc_590 ;
        if{IntOp i32, some "#12"}: LocInfoE loc_590 ((LocInfoE loc_591 (use{IntOp i32} (LocInfoE loc_592 ("m")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_593 (i2v 1 i32)))
        then
        locinfo: loc_526 ;
          Goto "#30"
        else
        locinfo: loc_526 ;
          Goto "#31"
      ]> (
      <[ "#8" :=
        locinfo: loc_516 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_601 (&(LocInfoE loc_602 ("n")))) ;
        locinfo: loc_518 ;
        Goto "#5"
      ]> (
      <[ "#9" :=
        locinfo: loc_582 ;
        if{IntOp i32, some "#14"}: LocInfoE loc_582 ((LocInfoE loc_583 (use{PtrOp} (LocInfoE loc_584 ("p1")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_585 (NULL)))
        then
        locinfo: loc_531 ;
          Goto "#28"
        else
        locinfo: loc_531 ;
          Goto "#29"
      ]> ∅))))))))))))))))))))))))))))))))))))
    )
  }
end code
end RefinedCExamples.examples.tests.generated_code
