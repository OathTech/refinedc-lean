import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.intptr.generated_code
/- Generated from [examples/intptr.c]. -/
section code
  def file_0 : String := "examples/intptr.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 21 2 21 30
  def loc_12 : location_info := LocationInfo file_0 23 2 23 11
  def loc_13 : location_info := LocationInfo file_0 23 9 23 10
  def loc_14 : location_info := LocationInfo file_0 23 9 23 10
  def loc_15 : location_info := LocationInfo file_0 21 16 21 29
  def loc_16 : location_info := LocationInfo file_0 21 28 21 29
  def loc_17 : location_info := LocationInfo file_0 21 28 21 29
  def loc_22 : location_info := LocationInfo file_0 31 2 31 30
  def loc_23 : location_info := LocationInfo file_0 32 2 32 11
  def loc_24 : location_info := LocationInfo file_0 32 9 32 10
  def loc_25 : location_info := LocationInfo file_0 32 9 32 10
  def loc_26 : location_info := LocationInfo file_0 31 16 31 29
  def loc_27 : location_info := LocationInfo file_0 31 28 31 29
  def loc_28 : location_info := LocationInfo file_0 31 28 31 29
  def loc_33 : location_info := LocationInfo file_0 40 2 40 30
  def loc_34 : location_info := LocationInfo file_0 41 2 41 15
  def loc_35 : location_info := LocationInfo file_0 41 9 41 14
  def loc_36 : location_info := LocationInfo file_0 41 9 41 10
  def loc_37 : location_info := LocationInfo file_0 41 9 41 10
  def loc_38 : location_info := LocationInfo file_0 41 13 41 14
  def loc_39 : location_info := LocationInfo file_0 40 16 40 29
  def loc_40 : location_info := LocationInfo file_0 40 28 40 29
  def loc_41 : location_info := LocationInfo file_0 40 28 40 29
  def loc_46 : location_info := LocationInfo file_0 49 2 49 32
  def loc_47 : location_info := LocationInfo file_0 50 2 50 32
  def loc_48 : location_info := LocationInfo file_0 52 2 54 3
  def loc_49 : location_info := LocationInfo file_0 56 2 56 12
  def loc_50 : location_info := LocationInfo file_0 56 9 56 11
  def loc_51 : location_info := LocationInfo file_0 56 9 56 11
  def loc_52 : location_info := LocationInfo file_0 52 14 54 3
  def loc_53 : location_info := LocationInfo file_0 53 4 53 14
  def loc_54 : location_info := LocationInfo file_0 53 11 53 13
  def loc_55 : location_info := LocationInfo file_0 53 11 53 13
  def loc_56 : location_info := LocationInfo file_0 52 2 54 3
  def loc_57 : location_info := LocationInfo file_0 52 5 52 13
  def loc_58 : location_info := LocationInfo file_0 52 5 52 7
  def loc_59 : location_info := LocationInfo file_0 52 5 52 7
  def loc_60 : location_info := LocationInfo file_0 52 11 52 13
  def loc_61 : location_info := LocationInfo file_0 52 11 52 13
  def loc_62 : location_info := LocationInfo file_0 50 17 50 31
  def loc_63 : location_info := LocationInfo file_0 50 29 50 31
  def loc_64 : location_info := LocationInfo file_0 50 29 50 31
  def loc_67 : location_info := LocationInfo file_0 49 17 49 31
  def loc_68 : location_info := LocationInfo file_0 49 29 49 31
  def loc_69 : location_info := LocationInfo file_0 49 29 49 31
  def loc_74 : location_info := LocationInfo file_0 64 2 64 32
  def loc_75 : location_info := LocationInfo file_0 65 2 65 32
  def loc_76 : location_info := LocationInfo file_0 67 2 69 3
  def loc_77 : location_info := LocationInfo file_0 71 2 71 12
  def loc_78 : location_info := LocationInfo file_0 71 9 71 11
  def loc_79 : location_info := LocationInfo file_0 71 9 71 11
  def loc_80 : location_info := LocationInfo file_0 67 14 69 3
  def loc_81 : location_info := LocationInfo file_0 68 4 68 14
  def loc_82 : location_info := LocationInfo file_0 68 11 68 13
  def loc_83 : location_info := LocationInfo file_0 68 11 68 13
  def loc_84 : location_info := LocationInfo file_0 67 2 69 3
  def loc_85 : location_info := LocationInfo file_0 67 5 67 13
  def loc_86 : location_info := LocationInfo file_0 67 5 67 7
  def loc_87 : location_info := LocationInfo file_0 67 5 67 7
  def loc_88 : location_info := LocationInfo file_0 67 11 67 13
  def loc_89 : location_info := LocationInfo file_0 67 11 67 13
  def loc_90 : location_info := LocationInfo file_0 65 17 65 31
  def loc_91 : location_info := LocationInfo file_0 65 29 65 31
  def loc_92 : location_info := LocationInfo file_0 65 29 65 31
  def loc_95 : location_info := LocationInfo file_0 64 17 64 31
  def loc_96 : location_info := LocationInfo file_0 64 29 64 31
  def loc_97 : location_info := LocationInfo file_0 64 29 64 31
  def loc_102 : location_info := LocationInfo file_0 79 2 79 12
  def loc_103 : location_info := LocationInfo file_0 80 2 80 12
  def loc_104 : location_info := LocationInfo file_0 81 2 81 30
  def loc_105 : location_info := LocationInfo file_0 82 2 82 30
  def loc_106 : location_info := LocationInfo file_0 84 2 85 18
  def loc_107 : location_info := LocationInfo file_0 87 2 88 43
  def loc_108 : location_info := LocationInfo file_0 87 13 87 49
  def loc_109 : location_info := LocationInfo file_0 87 15 87 31
  def loc_110 : location_info := LocationInfo file_0 87 32 87 47
  def loc_111 : location_info := LocationInfo file_0 87 39 87 45
  def loc_112 : location_info := LocationInfo file_0 87 39 87 40
  def loc_113 : location_info := LocationInfo file_0 87 39 87 40
  def loc_114 : location_info := LocationInfo file_0 87 44 87 45
  def loc_115 : location_info := LocationInfo file_0 87 22 87 29
  def loc_116 : location_info := LocationInfo file_0 87 22 87 23
  def loc_117 : location_info := LocationInfo file_0 87 22 87 23
  def loc_118 : location_info := LocationInfo file_0 87 27 87 29
  def loc_119 : location_info := LocationInfo file_0 88 7 88 43
  def loc_120 : location_info := LocationInfo file_0 88 9 88 25
  def loc_121 : location_info := LocationInfo file_0 88 26 88 41
  def loc_122 : location_info := LocationInfo file_0 88 33 88 39
  def loc_123 : location_info := LocationInfo file_0 88 33 88 34
  def loc_124 : location_info := LocationInfo file_0 88 33 88 34
  def loc_125 : location_info := LocationInfo file_0 88 38 88 39
  def loc_126 : location_info := LocationInfo file_0 88 16 88 23
  def loc_127 : location_info := LocationInfo file_0 88 16 88 17
  def loc_128 : location_info := LocationInfo file_0 88 16 88 17
  def loc_129 : location_info := LocationInfo file_0 88 21 88 23
  def loc_130 : location_info := LocationInfo file_0 87 6 87 11
  def loc_131 : location_info := LocationInfo file_0 87 6 87 7
  def loc_132 : location_info := LocationInfo file_0 87 6 87 7
  def loc_133 : location_info := LocationInfo file_0 87 10 87 11
  def loc_134 : location_info := LocationInfo file_0 87 10 87 11
  def loc_135 : location_info := LocationInfo file_0 84 13 84 24
  def loc_136 : location_info := LocationInfo file_0 84 15 84 22
  def loc_137 : location_info := LocationInfo file_0 84 15 84 16
  def loc_138 : location_info := LocationInfo file_0 84 19 84 21
  def loc_139 : location_info := LocationInfo file_0 85 7 85 18
  def loc_140 : location_info := LocationInfo file_0 85 9 85 16
  def loc_141 : location_info := LocationInfo file_0 85 9 85 10
  def loc_142 : location_info := LocationInfo file_0 85 13 85 15
  def loc_143 : location_info := LocationInfo file_0 84 6 84 11
  def loc_144 : location_info := LocationInfo file_0 84 6 84 7
  def loc_145 : location_info := LocationInfo file_0 84 6 84 7
  def loc_146 : location_info := LocationInfo file_0 84 10 84 11
  def loc_147 : location_info := LocationInfo file_0 84 10 84 11
  def loc_148 : location_info := LocationInfo file_0 82 16 82 29
  def loc_149 : location_info := LocationInfo file_0 82 27 82 29
  def loc_150 : location_info := LocationInfo file_0 82 28 82 29
  def loc_153 : location_info := LocationInfo file_0 81 16 81 29
  def loc_154 : location_info := LocationInfo file_0 81 27 81 29
  def loc_155 : location_info := LocationInfo file_0 81 28 81 29
  def loc_158 : location_info := LocationInfo file_0 80 10 80 11
  def loc_161 : location_info := LocationInfo file_0 79 10 79 11
  def loc_166 : location_info := LocationInfo file_0 98 2 98 30
  def loc_167 : location_info := LocationInfo file_0 99 2 99 22
  def loc_168 : location_info := LocationInfo file_0 100 2 100 11
  def loc_169 : location_info := LocationInfo file_0 100 9 100 10
  def loc_170 : location_info := LocationInfo file_0 100 9 100 10
  def loc_171 : location_info := LocationInfo file_0 99 12 99 21
  def loc_172 : location_info := LocationInfo file_0 99 20 99 21
  def loc_173 : location_info := LocationInfo file_0 99 20 99 21
  def loc_176 : location_info := LocationInfo file_0 98 16 98 29
  def loc_177 : location_info := LocationInfo file_0 98 28 98 29
  def loc_178 : location_info := LocationInfo file_0 98 28 98 29
  def loc_183 : location_info := LocationInfo file_0 109 2 109 30
  def loc_184 : location_info := LocationInfo file_0 110 2 110 28
  def loc_185 : location_info := LocationInfo file_0 111 2 111 11
  def loc_186 : location_info := LocationInfo file_0 111 9 111 10
  def loc_187 : location_info := LocationInfo file_0 111 9 111 10
  def loc_188 : location_info := LocationInfo file_0 110 12 110 27
  def loc_189 : location_info := LocationInfo file_0 110 20 110 27
  def loc_190 : location_info := LocationInfo file_0 110 21 110 22
  def loc_191 : location_info := LocationInfo file_0 110 21 110 22
  def loc_192 : location_info := LocationInfo file_0 110 25 110 26
  def loc_195 : location_info := LocationInfo file_0 109 16 109 29
  def loc_196 : location_info := LocationInfo file_0 109 28 109 29
  def loc_197 : location_info := LocationInfo file_0 109 28 109 29
  def loc_202 : location_info := LocationInfo file_0 119 2 119 30
  def loc_203 : location_info := LocationInfo file_0 120 2 120 22
  def loc_204 : location_info := LocationInfo file_0 121 2 121 29
  def loc_205 : location_info := LocationInfo file_0 121 9 121 28
  def loc_206 : location_info := LocationInfo file_0 121 9 121 22
  def loc_207 : location_info := LocationInfo file_0 121 9 121 22
  def loc_208 : location_info := LocationInfo file_0 121 23 121 24
  def loc_209 : location_info := LocationInfo file_0 121 23 121 24
  def loc_210 : location_info := LocationInfo file_0 121 26 121 27
  def loc_211 : location_info := LocationInfo file_0 121 26 121 27
  def loc_212 : location_info := LocationInfo file_0 120 16 120 21
  def loc_213 : location_info := LocationInfo file_0 120 16 120 17
  def loc_214 : location_info := LocationInfo file_0 120 16 120 17
  def loc_215 : location_info := LocationInfo file_0 120 20 120 21
  def loc_218 : location_info := LocationInfo file_0 119 16 119 29
  def loc_219 : location_info := LocationInfo file_0 119 28 119 29
  def loc_220 : location_info := LocationInfo file_0 119 28 119 29
  def loc_225 : location_info := LocationInfo file_0 130 2 130 30
  def loc_226 : location_info := LocationInfo file_0 131 2 131 20
  def loc_227 : location_info := LocationInfo file_0 132 2 132 13
  def loc_228 : location_info := LocationInfo file_0 133 2 133 11
  def loc_229 : location_info := LocationInfo file_0 133 9 133 10
  def loc_230 : location_info := LocationInfo file_0 133 9 133 10
  def loc_231 : location_info := LocationInfo file_0 132 10 132 12
  def loc_232 : location_info := LocationInfo file_0 132 10 132 12
  def loc_233 : location_info := LocationInfo file_0 132 11 132 12
  def loc_234 : location_info := LocationInfo file_0 132 11 132 12
  def loc_237 : location_info := LocationInfo file_0 131 11 131 19
  def loc_238 : location_info := LocationInfo file_0 131 18 131 19
  def loc_239 : location_info := LocationInfo file_0 131 18 131 19
  def loc_242 : location_info := LocationInfo file_0 130 16 130 29
  def loc_243 : location_info := LocationInfo file_0 130 28 130 29
  def loc_244 : location_info := LocationInfo file_0 130 28 130 29
  def loc_249 : location_info := LocationInfo file_0 142 2 142 30
  def loc_250 : location_info := LocationInfo file_0 143 2 143 22
  def loc_251 : location_info := LocationInfo file_0 144 2 144 38
  def loc_252 : location_info := LocationInfo file_0 145 2 145 13
  def loc_253 : location_info := LocationInfo file_0 146 2 146 11
  def loc_254 : location_info := LocationInfo file_0 146 9 146 10
  def loc_255 : location_info := LocationInfo file_0 146 9 146 10
  def loc_256 : location_info := LocationInfo file_0 145 10 145 12
  def loc_257 : location_info := LocationInfo file_0 145 10 145 12
  def loc_258 : location_info := LocationInfo file_0 145 11 145 12
  def loc_259 : location_info := LocationInfo file_0 145 11 145 12
  def loc_262 : location_info := LocationInfo file_0 144 11 144 37
  def loc_263 : location_info := LocationInfo file_0 144 18 144 37
  def loc_264 : location_info := LocationInfo file_0 144 18 144 31
  def loc_265 : location_info := LocationInfo file_0 144 18 144 31
  def loc_266 : location_info := LocationInfo file_0 144 32 144 33
  def loc_267 : location_info := LocationInfo file_0 144 32 144 33
  def loc_268 : location_info := LocationInfo file_0 144 35 144 36
  def loc_269 : location_info := LocationInfo file_0 144 35 144 36
  def loc_272 : location_info := LocationInfo file_0 143 16 143 21
  def loc_273 : location_info := LocationInfo file_0 143 16 143 17
  def loc_274 : location_info := LocationInfo file_0 143 16 143 17
  def loc_275 : location_info := LocationInfo file_0 143 20 143 21
  def loc_278 : location_info := LocationInfo file_0 142 16 142 29
  def loc_279 : location_info := LocationInfo file_0 142 28 142 29
  def loc_280 : location_info := LocationInfo file_0 142 28 142 29
  def loc_285 : location_info := LocationInfo file_0 155 2 155 30
  def loc_286 : location_info := LocationInfo file_0 156 2 156 42
  def loc_287 : location_info := LocationInfo file_0 157 2 157 12
  def loc_288 : location_info := LocationInfo file_0 157 9 157 11
  def loc_289 : location_info := LocationInfo file_0 157 9 157 11
  def loc_290 : location_info := LocationInfo file_0 157 10 157 11
  def loc_291 : location_info := LocationInfo file_0 157 10 157 11
  def loc_292 : location_info := LocationInfo file_0 156 11 156 41
  def loc_293 : location_info := LocationInfo file_0 156 18 156 41
  def loc_294 : location_info := LocationInfo file_0 156 18 156 31
  def loc_295 : location_info := LocationInfo file_0 156 18 156 31
  def loc_296 : location_info := LocationInfo file_0 156 32 156 37
  def loc_297 : location_info := LocationInfo file_0 156 32 156 33
  def loc_298 : location_info := LocationInfo file_0 156 32 156 33
  def loc_299 : location_info := LocationInfo file_0 156 36 156 37
  def loc_300 : location_info := LocationInfo file_0 156 39 156 40
  def loc_301 : location_info := LocationInfo file_0 156 39 156 40
  def loc_304 : location_info := LocationInfo file_0 155 16 155 29
  def loc_305 : location_info := LocationInfo file_0 155 28 155 29
  def loc_306 : location_info := LocationInfo file_0 155 28 155 29
  def loc_311 : location_info := LocationInfo file_0 166 2 166 30
  def loc_312 : location_info := LocationInfo file_0 167 2 167 22
  def loc_313 : location_info := LocationInfo file_0 168 2 168 38
  def loc_314 : location_info := LocationInfo file_0 169 2 169 12
  def loc_315 : location_info := LocationInfo file_0 169 9 169 11
  def loc_316 : location_info := LocationInfo file_0 169 9 169 11
  def loc_317 : location_info := LocationInfo file_0 169 10 169 11
  def loc_318 : location_info := LocationInfo file_0 169 10 169 11
  def loc_319 : location_info := LocationInfo file_0 168 11 168 37
  def loc_320 : location_info := LocationInfo file_0 168 18 168 37
  def loc_321 : location_info := LocationInfo file_0 168 18 168 31
  def loc_322 : location_info := LocationInfo file_0 168 18 168 31
  def loc_323 : location_info := LocationInfo file_0 168 32 168 33
  def loc_324 : location_info := LocationInfo file_0 168 32 168 33
  def loc_325 : location_info := LocationInfo file_0 168 35 168 36
  def loc_326 : location_info := LocationInfo file_0 168 35 168 36
  def loc_329 : location_info := LocationInfo file_0 167 16 167 21
  def loc_330 : location_info := LocationInfo file_0 167 16 167 17
  def loc_331 : location_info := LocationInfo file_0 167 16 167 17
  def loc_332 : location_info := LocationInfo file_0 167 20 167 21
  def loc_335 : location_info := LocationInfo file_0 166 16 166 29
  def loc_336 : location_info := LocationInfo file_0 166 28 166 29
  def loc_337 : location_info := LocationInfo file_0 166 28 166 29
  def loc_342 : location_info := LocationInfo file_0 174 2 174 11
  def loc_343 : location_info := LocationInfo file_0 175 2 175 11
  def loc_344 : location_info := LocationInfo file_0 176 2 176 17
  def loc_345 : location_info := LocationInfo file_0 177 2 177 36
  def loc_346 : location_info := LocationInfo file_0 178 2 178 12
  def loc_347 : location_info := LocationInfo file_0 178 9 178 11
  def loc_348 : location_info := LocationInfo file_0 178 9 178 11
  def loc_349 : location_info := LocationInfo file_0 178 10 178 11
  def loc_350 : location_info := LocationInfo file_0 178 10 178 11
  def loc_351 : location_info := LocationInfo file_0 177 11 177 35
  def loc_352 : location_info := LocationInfo file_0 177 11 177 31
  def loc_353 : location_info := LocationInfo file_0 177 17 177 31
  def loc_354 : location_info := LocationInfo file_0 177 29 177 30
  def loc_355 : location_info := LocationInfo file_0 177 29 177 30
  def loc_356 : location_info := LocationInfo file_0 177 34 177 35
  def loc_359 : location_info := LocationInfo file_0 176 11 176 16
  def loc_360 : location_info := LocationInfo file_0 176 11 176 12
  def loc_361 : location_info := LocationInfo file_0 176 11 176 12
  def loc_362 : location_info := LocationInfo file_0 176 15 176 16
  def loc_365 : location_info := LocationInfo file_0 175 2 175 6
  def loc_366 : location_info := LocationInfo file_0 175 2 175 6
  def loc_367 : location_info := LocationInfo file_0 175 2 175 3
  def loc_368 : location_info := LocationInfo file_0 175 2 175 3
  def loc_369 : location_info := LocationInfo file_0 175 4 175 5
  def loc_370 : location_info := LocationInfo file_0 175 9 175 10
  def loc_373 : location_info := LocationInfo file_0 183 2 183 11
  def loc_374 : location_info := LocationInfo file_0 184 2 184 11
  def loc_375 : location_info := LocationInfo file_0 185 2 185 17
  def loc_376 : location_info := LocationInfo file_0 186 2 186 34
  def loc_377 : location_info := LocationInfo file_0 187 2 187 43
  def loc_378 : location_info := LocationInfo file_0 188 2 188 12
  def loc_379 : location_info := LocationInfo file_0 188 9 188 11
  def loc_380 : location_info := LocationInfo file_0 188 9 188 11
  def loc_381 : location_info := LocationInfo file_0 188 10 188 11
  def loc_382 : location_info := LocationInfo file_0 188 10 188 11
  def loc_383 : location_info := LocationInfo file_0 187 11 187 42
  def loc_384 : location_info := LocationInfo file_0 187 11 187 38
  def loc_385 : location_info := LocationInfo file_0 187 17 187 38
  def loc_386 : location_info := LocationInfo file_0 187 17 187 30
  def loc_387 : location_info := LocationInfo file_0 187 17 187 30
  def loc_388 : location_info := LocationInfo file_0 187 31 187 33
  def loc_389 : location_info := LocationInfo file_0 187 31 187 33
  def loc_390 : location_info := LocationInfo file_0 187 35 187 37
  def loc_391 : location_info := LocationInfo file_0 187 36 187 37
  def loc_392 : location_info := LocationInfo file_0 187 41 187 42
  def loc_395 : location_info := LocationInfo file_0 186 17 186 33
  def loc_396 : location_info := LocationInfo file_0 186 17 186 29
  def loc_397 : location_info := LocationInfo file_0 186 28 186 29
  def loc_398 : location_info := LocationInfo file_0 186 28 186 29
  def loc_399 : location_info := LocationInfo file_0 186 32 186 33
  def loc_402 : location_info := LocationInfo file_0 185 11 185 16
  def loc_403 : location_info := LocationInfo file_0 185 11 185 12
  def loc_404 : location_info := LocationInfo file_0 185 11 185 12
  def loc_405 : location_info := LocationInfo file_0 185 15 185 16
  def loc_408 : location_info := LocationInfo file_0 184 2 184 6
  def loc_409 : location_info := LocationInfo file_0 184 2 184 6
  def loc_410 : location_info := LocationInfo file_0 184 2 184 3
  def loc_411 : location_info := LocationInfo file_0 184 2 184 3
  def loc_412 : location_info := LocationInfo file_0 184 4 184 5
  def loc_413 : location_info := LocationInfo file_0 184 9 184 10
  def loc_416 : location_info := LocationInfo file_0 195 2 195 30
  def loc_417 : location_info := LocationInfo file_0 195 9 195 29
  def loc_418 : location_info := LocationInfo file_0 195 15 195 29

  /- Definition of struct [__cerbty_unnamed_tag_37]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_37 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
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

  /- Definition of function [int_ptr1]. -/
  def impl_int_ptr1 : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_15 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_16 (use{PtrOp} (LocInfoE loc_17 ("p"))))) ;
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (use{IntOp uintptr_t} (LocInfoE loc_14 ("i"))))
      ]> ∅
    )
  }

  /- Definition of function [int_ptr2]. -/
  def impl_int_ptr2 : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_26 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_27 (use{PtrOp} (LocInfoE loc_28 ("p"))))) ;
        locinfo: loc_23 ;
        Return (LocInfoE loc_24 (use{IntOp uintptr_t} (LocInfoE loc_25 ("i"))))
      ]> ∅
    )
  }

  /- Definition of function [int_ptr3]. -/
  def impl_int_ptr3 : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_39 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_40 (use{PtrOp} (LocInfoE loc_41 ("p"))))) ;
        locinfo: loc_34 ;
        Return (LocInfoE loc_35 ((LocInfoE loc_36 (use{IntOp uintptr_t} (LocInfoE loc_37 ("i")))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_38 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_38 (i2v 0 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [min_ptr_val1]. -/
  def impl_min_ptr_val1 : function := {
    f_args := [
      ("p1", void*),
      ("p2", void*)
    ],
    f_local_vars := [
      ("i2", it_layout uintptr_t),
      ("i1", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i1" <-{ IntOp uintptr_t }
          LocInfoE loc_67 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_68 (use{PtrOp} (LocInfoE loc_69 ("p1"))))) ;
        "i2" <-{ IntOp uintptr_t }
          LocInfoE loc_62 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("p2"))))) ;
        locinfo: loc_57 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_57 ((LocInfoE loc_58 (use{IntOp uintptr_t} (LocInfoE loc_59 ("i1")))) ≤{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_60 (use{IntOp uintptr_t} (LocInfoE loc_61 ("i2")))))
        then
        locinfo: loc_53 ;
          Goto "#2"
        else
        locinfo: loc_49 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_49 ;
        Return (LocInfoE loc_50 (use{IntOp uintptr_t} (LocInfoE loc_51 ("i2"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_53 ;
        Return (LocInfoE loc_54 (use{IntOp uintptr_t} (LocInfoE loc_55 ("i1"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_49 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [min_ptr_val2]. -/
  def impl_min_ptr_val2 : function := {
    f_args := [
      ("p1", void*),
      ("p2", void*)
    ],
    f_local_vars := [
      ("i2", it_layout uintptr_t),
      ("i1", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i1" <-{ IntOp uintptr_t }
          LocInfoE loc_95 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_96 (use{PtrOp} (LocInfoE loc_97 ("p1"))))) ;
        "i2" <-{ IntOp uintptr_t }
          LocInfoE loc_90 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_91 (use{PtrOp} (LocInfoE loc_92 ("p2"))))) ;
        locinfo: loc_85 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_85 ((LocInfoE loc_86 (use{IntOp uintptr_t} (LocInfoE loc_87 ("i1")))) ≤{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_88 (use{IntOp uintptr_t} (LocInfoE loc_89 ("i2")))))
        then
        locinfo: loc_81 ;
          Goto "#2"
        else
        locinfo: loc_77 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_77 ;
        Return (LocInfoE loc_78 (use{IntOp uintptr_t} (LocInfoE loc_79 ("i2"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_81 ;
        Return (LocInfoE loc_82 (use{IntOp uintptr_t} (LocInfoE loc_83 ("i1"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_77 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [pointer_to_integer_comp_det]. -/
  def impl_pointer_to_integer_comp_det : function := {
    f_args := [
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("x", it_layout i32),
      ("y", it_layout i32),
      ("j", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 } LocInfoE loc_161 (i2v 0 i32) ;
        "y" <-{ IntOp i32 } LocInfoE loc_158 (i2v 0 i32) ;
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_153 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_154 (&(LocInfoE loc_155 ("x"))))) ;
        "j" <-{ IntOp uintptr_t }
          LocInfoE loc_148 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_149 (&(LocInfoE loc_150 ("y"))))) ;
        locinfo: loc_143 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_143 ((LocInfoE loc_144 (use{IntOp uintptr_t} (LocInfoE loc_145 ("i")))) <{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_146 (use{IntOp uintptr_t} (LocInfoE loc_147 ("j")))))
        then
        locinfo: loc_136 ;
          Goto "#4"
        else
        locinfo: loc_140 ;
          Goto "#5"
      ]> (
      <[ "#1" :=
        locinfo: loc_130 ;
        if{IntOp i32, none}: LocInfoE loc_130 ((LocInfoE loc_131 (use{IntOp uintptr_t} (LocInfoE loc_132 ("i")))) <{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_133 (use{IntOp uintptr_t} (LocInfoE loc_134 ("j")))))
        then
        locinfo: loc_109 ;
          Goto "#2"
        else
        locinfo: loc_120 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_109 ;
        assert{IntOp i32}: (LocInfoE loc_115 ((LocInfoE loc_116 (use{IntOp i32} (LocInfoE loc_117 ("y")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_118 (i2v 10 i32)))) ;
        locinfo: loc_110 ;
        assert{IntOp i32}: (LocInfoE loc_111 ((LocInfoE loc_112 (use{IntOp i32} (LocInfoE loc_113 ("x")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_114 (i2v 0 i32)))) ;
        Return (VOID)
      ]> (
      <[ "#3" :=
        locinfo: loc_120 ;
        assert{IntOp i32}: (LocInfoE loc_126 ((LocInfoE loc_127 (use{IntOp i32} (LocInfoE loc_128 ("x")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_129 (i2v 10 i32)))) ;
        locinfo: loc_121 ;
        assert{IntOp i32}: (LocInfoE loc_122 ((LocInfoE loc_123 (use{IntOp i32} (LocInfoE loc_124 ("y")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_125 (i2v 0 i32)))) ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_136 ;
        LocInfoE loc_137 ("y") <-{ IntOp i32 }
          LocInfoE loc_138 (i2v 10 i32) ;
        locinfo: loc_130 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_140 ;
        LocInfoE loc_141 ("x") <-{ IntOp i32 }
          LocInfoE loc_142 (i2v 10 i32) ;
        locinfo: loc_130 ;
        Goto "#1"
      ]> ∅)))))
    )
  }

  /- Definition of function [roundtrip1]. -/
  def impl_roundtrip1 : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("q", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_176 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_177 (use{PtrOp} (LocInfoE loc_178 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_171 (UnOp (CastOp <| PtrOp) (IntOp uintptr_t) (LocInfoE loc_172 (use{IntOp uintptr_t} (LocInfoE loc_173 ("i"))))) ;
        locinfo: loc_168 ;
        Return (LocInfoE loc_169 (use{PtrOp} (LocInfoE loc_170 ("q"))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip2]. -/
  def impl_roundtrip2 : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("q", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_195 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_196 (use{PtrOp} (LocInfoE loc_197 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_188 (UnOp (CastOp <| PtrOp) (IntOp uintptr_t) (LocInfoE loc_189 ((LocInfoE loc_190 (use{IntOp uintptr_t} (LocInfoE loc_191 ("i")))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_192 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_192 (i2v 0 i32))))))) ;
        locinfo: loc_185 ;
        Return (LocInfoE loc_186 (use{PtrOp} (LocInfoE loc_187 ("q"))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip3]. -/
  def impl_roundtrip3 (global_copy_alloc_id : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("k", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_218 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_219 (use{PtrOp} (LocInfoE loc_220 ("p"))))) ;
        "k" <-{ IntOp uintptr_t }
          LocInfoE loc_212 ((LocInfoE loc_213 (use{IntOp uintptr_t} (LocInfoE loc_214 ("i")))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_215 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_215 (i2v 0 i32))))) ;
        locinfo: loc_204 ;
        Return (LocInfoE loc_205 (Call (LocInfoE loc_207 (global_copy_alloc_id)) [ LocInfoE loc_208 (use{IntOp uintptr_t} (LocInfoE loc_209 ("k"))) ,
               LocInfoE loc_210 (use{PtrOp} (LocInfoE loc_211 ("p"))) ]))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip_and_read1]. -/
  def impl_roundtrip_and_read1 : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("r", it_layout i32),
      ("q", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_242 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_243 (use{PtrOp} (LocInfoE loc_244 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_237 (UnOp (CastOp <| PtrOp) (IntOp uintptr_t) (LocInfoE loc_238 (use{IntOp uintptr_t} (LocInfoE loc_239 ("i"))))) ;
        "r" <-{ IntOp i32 }
          LocInfoE loc_231 (use{IntOp i32} (LocInfoE loc_233 (!{PtrOp} (LocInfoE loc_234 ("q"))))) ;
        locinfo: loc_228 ;
        Return (LocInfoE loc_229 (use{IntOp i32} (LocInfoE loc_230 ("r"))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip_and_read2]. -/
  def impl_roundtrip_and_read2 (global_copy_alloc_id : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("r", it_layout i32),
      ("q", void*),
      ("j", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_278 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_279 (use{PtrOp} (LocInfoE loc_280 ("p"))))) ;
        "j" <-{ IntOp uintptr_t }
          LocInfoE loc_272 ((LocInfoE loc_273 (use{IntOp uintptr_t} (LocInfoE loc_274 ("i")))) ×{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_275 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_275 (i2v 1 i32))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_262 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_263 (Call (LocInfoE loc_265 (global_copy_alloc_id)) [ LocInfoE loc_266 (use{IntOp uintptr_t} (LocInfoE loc_267 ("j"))) ,
          LocInfoE loc_268 (use{PtrOp} (LocInfoE loc_269 ("p"))) ]))) ;
        "r" <-{ IntOp i32 }
          LocInfoE loc_256 (use{IntOp i32} (LocInfoE loc_258 (!{PtrOp} (LocInfoE loc_259 ("q"))))) ;
        locinfo: loc_253 ;
        Return (LocInfoE loc_254 (use{IntOp i32} (LocInfoE loc_255 ("r"))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip_and_read3]. -/
  def impl_roundtrip_and_read3 (global_copy_alloc_id : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("q", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_304 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_305 (use{PtrOp} (LocInfoE loc_306 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_292 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_293 (Call (LocInfoE loc_295 (global_copy_alloc_id)) [ LocInfoE loc_296 ((LocInfoE loc_297 (use{IntOp uintptr_t} (LocInfoE loc_298 ("i")))) ×{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_299 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_299 (i2v 1 i32))))) ,
          LocInfoE loc_300 (use{PtrOp} (LocInfoE loc_301 ("p"))) ]))) ;
        locinfo: loc_287 ;
        Return (LocInfoE loc_288 (use{IntOp i32} (LocInfoE loc_290 (!{PtrOp} (LocInfoE loc_291 ("q"))))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip_and_read4]. -/
  def impl_roundtrip_and_read4 (global_copy_alloc_id : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("q", void*),
      ("j", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_335 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_336 (use{PtrOp} (LocInfoE loc_337 ("p"))))) ;
        "j" <-{ IntOp uintptr_t }
          LocInfoE loc_329 ((LocInfoE loc_330 (use{IntOp uintptr_t} (LocInfoE loc_331 ("i")))) ×{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_332 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_332 (i2v 1 i32))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_319 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_320 (Call (LocInfoE loc_322 (global_copy_alloc_id)) [ LocInfoE loc_323 (use{IntOp uintptr_t} (LocInfoE loc_324 ("j"))) ,
          LocInfoE loc_325 (use{PtrOp} (LocInfoE loc_326 ("p"))) ]))) ;
        locinfo: loc_314 ;
        Return (LocInfoE loc_315 (use{IntOp i32} (LocInfoE loc_317 (!{PtrOp} (LocInfoE loc_318 ("q"))))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip_and_read_past_the_end]. -/
  def impl_roundtrip_and_read_past_the_end : function := {
    f_args := [
    ],
    f_local_vars := [
      ("x", mk_array_layout (it_layout i32) 1),
      ("q", void*),
      ("p", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_343 ;
        LocInfoE loc_366 ((LocInfoE loc_368 ("x")) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_369 (i2v 0 i32))) <-{ IntOp i32 }
          LocInfoE loc_370 (i2v 0 i32) ;
        "p" <-{ PtrOp }
          LocInfoE loc_359 ((LocInfoE loc_360 (&(LocInfoE loc_361 ("x")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_362 (i2v 1 i32))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_351 ((LocInfoE loc_352 (UnOp (CastOp <| PtrOp) (IntOp uintptr_t) (LocInfoE loc_353 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_354 (use{PtrOp} (LocInfoE loc_355 ("p")))))))) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_356 (i2v 1 i32))) ;
        locinfo: loc_346 ;
        Return (LocInfoE loc_347 (use{IntOp i32} (LocInfoE loc_349 (!{PtrOp} (LocInfoE loc_350 ("q"))))))
      ]> ∅
    )
  }

  /- Definition of function [roundtrip_and_read_past_the_end_copy_alloc_id]. -/
  def impl_roundtrip_and_read_past_the_end_copy_alloc_id (global_copy_alloc_id : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("x", mk_array_layout (it_layout i32) 1),
      ("q", void*),
      ("p", void*),
      ("pi", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_374 ;
        LocInfoE loc_409 ((LocInfoE loc_411 ("x")) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_412 (i2v 0 i32))) <-{ IntOp i32 }
          LocInfoE loc_413 (i2v 0 i32) ;
        "p" <-{ PtrOp }
          LocInfoE loc_402 ((LocInfoE loc_403 (&(LocInfoE loc_404 ("x")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_405 (i2v 1 i32))) ;
        "pi" <-{ IntOp uintptr_t }
          LocInfoE loc_395 ((LocInfoE loc_396 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_397 (use{PtrOp} (LocInfoE loc_398 ("p")))))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_399 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_399 (i2v 0 i32))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_383 ((LocInfoE loc_384 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_385 (Call (LocInfoE loc_387 (global_copy_alloc_id)) [ LocInfoE loc_388 (use{IntOp uintptr_t} (LocInfoE loc_389 ("pi"))) ,
          LocInfoE loc_390 (&(LocInfoE loc_391 ("x"))) ])))) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_392 (i2v 1 i32))) ;
        locinfo: loc_378 ;
        Return (LocInfoE loc_379 (use{IntOp i32} (LocInfoE loc_381 (!{PtrOp} (LocInfoE loc_382 ("q"))))))
      ]> ∅
    )
  }

  /- Definition of function [cast_NULL]. -/
  def impl_cast_NULL : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_416 ;
        Return (LocInfoE loc_417 (UnOp (CastOp <| IntOp i32) (PtrOp) (LocInfoE loc_418 (NULL))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.intptr.generated_code
