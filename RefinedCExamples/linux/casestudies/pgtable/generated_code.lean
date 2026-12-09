import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.linux.casestudies.pgtable.generated_code
/- Generated from [linux/casestudies/pgtable.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section code
  def file_0 : String := "linux/casestudies/pgtable.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 44 4 44 24
  def loc_12 : location_info := LocationInfo file_0 44 11 44 23
  def loc_13 : location_info := LocationInfo file_0 44 12 44 15
  def loc_14 : location_info := LocationInfo file_0 44 19 44 22
  def loc_15 : location_info := LocationInfo file_0 44 19 44 22
  def loc_18 : location_info := LocationInfo file_0 67 4 67 84
  def loc_19 : location_info := LocationInfo file_0 67 11 67 83
  def loc_20 : location_info := LocationInfo file_0 67 12 67 39
  def loc_21 : location_info := LocationInfo file_0 67 13 67 34
  def loc_22 : location_info := LocationInfo file_0 67 13 67 19
  def loc_23 : location_info := LocationInfo file_0 67 15 67 18
  def loc_24 : location_info := LocationInfo file_0 67 22 67 34
  def loc_25 : location_info := LocationInfo file_0 67 23 67 26
  def loc_26 : location_info := LocationInfo file_0 67 30 67 33
  def loc_27 : location_info := LocationInfo file_0 67 30 67 33
  def loc_28 : location_info := LocationInfo file_0 67 37 67 38
  def loc_29 : location_info := LocationInfo file_0 67 42 67 82
  def loc_30 : location_info := LocationInfo file_0 67 43 67 47
  def loc_31 : location_info := LocationInfo file_0 67 44 67 47
  def loc_32 : location_info := LocationInfo file_0 67 51 67 81
  def loc_33 : location_info := LocationInfo file_0 67 52 67 74
  def loc_34 : location_info := LocationInfo file_0 67 52 67 70
  def loc_35 : location_info := LocationInfo file_0 67 53 67 65
  def loc_36 : location_info := LocationInfo file_0 67 68 67 69
  def loc_37 : location_info := LocationInfo file_0 67 73 67 74
  def loc_38 : location_info := LocationInfo file_0 67 77 67 80
  def loc_39 : location_info := LocationInfo file_0 67 77 67 80
  def loc_42 : location_info := LocationInfo file_0 98 4 98 64
  def loc_43 : location_info := LocationInfo file_0 98 11 98 63
  def loc_44 : location_info := LocationInfo file_0 98 12 98 30
  def loc_45 : location_info := LocationInfo file_0 98 13 98 19
  def loc_46 : location_info := LocationInfo file_0 98 13 98 19
  def loc_47 : location_info := LocationInfo file_0 98 22 98 29
  def loc_48 : location_info := LocationInfo file_0 98 22 98 29
  def loc_49 : location_info := LocationInfo file_0 98 34 98 62
  def loc_50 : location_info := LocationInfo file_0 98 35 98 57
  def loc_51 : location_info := LocationInfo file_0 98 35 98 50
  def loc_52 : location_info := LocationInfo file_0 98 35 98 50
  def loc_53 : location_info := LocationInfo file_0 98 51 98 56
  def loc_54 : location_info := LocationInfo file_0 98 51 98 56
  def loc_55 : location_info := LocationInfo file_0 98 60 98 61
  def loc_58 : location_info := LocationInfo file_0 126 4 126 62
  def loc_59 : location_info := LocationInfo file_0 126 11 126 61
  def loc_60 : location_info := LocationInfo file_0 126 11 126 51
  def loc_61 : location_info := LocationInfo file_0 126 12 126 18
  def loc_62 : location_info := LocationInfo file_0 126 12 126 18
  def loc_63 : location_info := LocationInfo file_0 126 22 126 50
  def loc_64 : location_info := LocationInfo file_0 126 23 126 45
  def loc_65 : location_info := LocationInfo file_0 126 23 126 38
  def loc_66 : location_info := LocationInfo file_0 126 23 126 38
  def loc_67 : location_info := LocationInfo file_0 126 39 126 44
  def loc_68 : location_info := LocationInfo file_0 126 39 126 44
  def loc_69 : location_info := LocationInfo file_0 126 48 126 49
  def loc_70 : location_info := LocationInfo file_0 126 54 126 61
  def loc_71 : location_info := LocationInfo file_0 126 54 126 61
  def loc_74 : location_info := LocationInfo file_0 216 4 216 31
  def loc_75 : location_info := LocationInfo file_0 216 11 216 30
  def loc_76 : location_info := LocationInfo file_0 216 11 216 12
  def loc_77 : location_info := LocationInfo file_0 216 16 216 30
  def loc_78 : location_info := LocationInfo file_0 216 17 216 20
  def loc_79 : location_info := LocationInfo file_0 216 17 216 20
  def loc_80 : location_info := LocationInfo file_0 216 23 216 29
  def loc_81 : location_info := LocationInfo file_0 216 23 216 26
  def loc_82 : location_info := LocationInfo file_0 216 23 216 26
  def loc_83 : location_info := LocationInfo file_0 216 27 216 28
  def loc_86 : location_info := LocationInfo file_0 227 4 228 17
  def loc_87 : location_info := LocationInfo file_0 229 4 230 17
  def loc_88 : location_info := LocationInfo file_0 231 4 231 39
  def loc_89 : location_info := LocationInfo file_0 231 11 231 38
  def loc_90 : location_info := LocationInfo file_0 231 11 231 33
  def loc_91 : location_info := LocationInfo file_0 231 11 231 20
  def loc_92 : location_info := LocationInfo file_0 231 11 231 20
  def loc_93 : location_info := LocationInfo file_0 231 21 231 27
  def loc_94 : location_info := LocationInfo file_0 231 21 231 24
  def loc_95 : location_info := LocationInfo file_0 231 21 231 24
  def loc_96 : location_info := LocationInfo file_0 231 25 231 26
  def loc_97 : location_info := LocationInfo file_0 231 29 231 32
  def loc_98 : location_info := LocationInfo file_0 231 29 231 32
  def loc_99 : location_info := LocationInfo file_0 231 37 231 38
  def loc_100 : location_info := LocationInfo file_0 230 8 230 17
  def loc_101 : location_info := LocationInfo file_0 230 15 230 16
  def loc_102 : location_info := LocationInfo file_0 229 4 230 17
  def loc_103 : location_info := LocationInfo file_0 229 8 229 27
  def loc_105 : location_info := LocationInfo file_0 229 9 229 27
  def loc_106 : location_info := LocationInfo file_0 229 9 229 22
  def loc_107 : location_info := LocationInfo file_0 229 9 229 22
  def loc_108 : location_info := LocationInfo file_0 229 23 229 26
  def loc_109 : location_info := LocationInfo file_0 229 23 229 26
  def loc_110 : location_info := LocationInfo file_0 228 8 228 17
  def loc_111 : location_info := LocationInfo file_0 228 15 228 16
  def loc_112 : location_info := LocationInfo file_0 227 4 228 17
  def loc_113 : location_info := LocationInfo file_0 227 8 227 23
  def loc_114 : location_info := LocationInfo file_0 227 8 227 13
  def loc_115 : location_info := LocationInfo file_0 227 8 227 13
  def loc_116 : location_info := LocationInfo file_0 227 17 227 23
  def loc_117 : location_info := LocationInfo file_0 227 17 227 19
  def loc_118 : location_info := LocationInfo file_0 227 22 227 23
  def loc_121 : location_info := LocationInfo file_0 240 4 240 26
  def loc_122 : location_info := LocationInfo file_0 241 4 241 32
  def loc_123 : location_info := LocationInfo file_0 241 5 241 12
  def loc_124 : location_info := LocationInfo file_0 241 7 241 11
  def loc_125 : location_info := LocationInfo file_0 241 7 241 11
  def loc_126 : location_info := LocationInfo file_0 241 15 241 30
  def loc_127 : location_info := LocationInfo file_0 241 16 241 19
  def loc_128 : location_info := LocationInfo file_0 241 16 241 19
  def loc_129 : location_info := LocationInfo file_0 241 22 241 29
  def loc_130 : location_info := LocationInfo file_0 241 23 241 29
  def loc_131 : location_info := LocationInfo file_0 241 23 241 26
  def loc_132 : location_info := LocationInfo file_0 241 23 241 26
  def loc_133 : location_info := LocationInfo file_0 241 27 241 28
  def loc_134 : location_info := LocationInfo file_0 240 20 240 25
  def loc_135 : location_info := LocationInfo file_0 240 20 240 25
  def loc_136 : location_info := LocationInfo file_0 240 21 240 25
  def loc_137 : location_info := LocationInfo file_0 240 21 240 25
  def loc_142 : location_info := LocationInfo file_0 249 4 249 41
  def loc_143 : location_info := LocationInfo file_0 251 4 252 53
  def loc_144 : location_info := LocationInfo file_0 254 4 254 15
  def loc_145 : location_info := LocationInfo file_0 254 11 254 14
  def loc_146 : location_info := LocationInfo file_0 254 11 254 14
  def loc_147 : location_info := LocationInfo file_0 252 8 252 53
  def loc_148 : location_info := LocationInfo file_0 252 8 252 11
  def loc_149 : location_info := LocationInfo file_0 252 8 252 53
  def loc_150 : location_info := LocationInfo file_0 252 8 252 53
  def loc_151 : location_info := LocationInfo file_0 252 8 252 11
  def loc_152 : location_info := LocationInfo file_0 252 15 252 52
  def loc_153 : location_info := LocationInfo file_0 252 15 252 25
  def loc_154 : location_info := LocationInfo file_0 252 15 252 25
  def loc_155 : location_info := LocationInfo file_0 252 26 252 41
  def loc_156 : location_info := LocationInfo file_0 252 26 252 33
  def loc_157 : location_info := LocationInfo file_0 252 26 252 33
  def loc_158 : location_info := LocationInfo file_0 252 34 252 36
  def loc_159 : location_info := LocationInfo file_0 252 38 252 40
  def loc_160 : location_info := LocationInfo file_0 252 43 252 51
  def loc_161 : location_info := LocationInfo file_0 252 43 252 45
  def loc_162 : location_info := LocationInfo file_0 252 43 252 45
  def loc_163 : location_info := LocationInfo file_0 252 49 252 51
  def loc_164 : location_info := LocationInfo file_0 251 4 252 53
  def loc_165 : location_info := LocationInfo file_0 251 8 251 16
  def loc_166 : location_info := LocationInfo file_0 251 8 251 10
  def loc_167 : location_info := LocationInfo file_0 251 14 251 16
  def loc_168 : location_info := LocationInfo file_0 249 20 249 40
  def loc_169 : location_info := LocationInfo file_0 249 20 249 22
  def loc_170 : location_info := LocationInfo file_0 249 20 249 22
  def loc_171 : location_info := LocationInfo file_0 249 25 249 40
  def loc_172 : location_info := LocationInfo file_0 249 25 249 32
  def loc_173 : location_info := LocationInfo file_0 249 25 249 32
  def loc_174 : location_info := LocationInfo file_0 249 33 249 35
  def loc_175 : location_info := LocationInfo file_0 249 37 249 39
  def loc_180 : location_info := LocationInfo file_0 268 4 268 79
  def loc_181 : location_info := LocationInfo file_0 269 4 269 33
  def loc_182 : location_info := LocationInfo file_0 270 4 270 18
  def loc_183 : location_info := LocationInfo file_0 271 4 271 33
  def loc_184 : location_info := LocationInfo file_0 273 4 273 16
  def loc_185 : location_info := LocationInfo file_0 273 4 273 9
  def loc_186 : location_info := LocationInfo file_0 273 5 273 9
  def loc_187 : location_info := LocationInfo file_0 273 5 273 9
  def loc_188 : location_info := LocationInfo file_0 273 12 273 15
  def loc_189 : location_info := LocationInfo file_0 273 12 273 15
  def loc_190 : location_info := LocationInfo file_0 271 12 271 30
  def loc_191 : location_info := LocationInfo file_0 271 12 271 25
  def loc_192 : location_info := LocationInfo file_0 271 12 271 25
  def loc_193 : location_info := LocationInfo file_0 271 26 271 29
  def loc_194 : location_info := LocationInfo file_0 271 26 271 29
  def loc_195 : location_info := LocationInfo file_0 270 4 270 7
  def loc_196 : location_info := LocationInfo file_0 270 4 270 18
  def loc_197 : location_info := LocationInfo file_0 270 4 270 18
  def loc_198 : location_info := LocationInfo file_0 270 4 270 7
  def loc_199 : location_info := LocationInfo file_0 270 11 270 17
  def loc_200 : location_info := LocationInfo file_0 270 11 270 14
  def loc_201 : location_info := LocationInfo file_0 270 11 270 14
  def loc_202 : location_info := LocationInfo file_0 270 15 270 16
  def loc_203 : location_info := LocationInfo file_0 269 4 269 7
  def loc_204 : location_info := LocationInfo file_0 269 4 269 33
  def loc_205 : location_info := LocationInfo file_0 269 4 269 33
  def loc_206 : location_info := LocationInfo file_0 269 4 269 7
  def loc_207 : location_info := LocationInfo file_0 269 11 269 32
  def loc_208 : location_info := LocationInfo file_0 269 11 269 21
  def loc_209 : location_info := LocationInfo file_0 269 11 269 21
  def loc_210 : location_info := LocationInfo file_0 269 22 269 28
  def loc_211 : location_info := LocationInfo file_0 269 22 269 25
  def loc_212 : location_info := LocationInfo file_0 269 22 269 25
  def loc_213 : location_info := LocationInfo file_0 269 26 269 27
  def loc_214 : location_info := LocationInfo file_0 269 30 269 31
  def loc_215 : location_info := LocationInfo file_0 268 33 268 78
  def loc_216 : location_info := LocationInfo file_0 268 33 268 48
  def loc_217 : location_info := LocationInfo file_0 268 33 268 48
  def loc_218 : location_info := LocationInfo file_0 268 49 268 77
  def loc_219 : location_info := LocationInfo file_0 268 49 268 69
  def loc_220 : location_info := LocationInfo file_0 268 49 268 69
  def loc_221 : location_info := LocationInfo file_0 268 49 268 69
  def loc_222 : location_info := LocationInfo file_0 268 49 268 55
  def loc_223 : location_info := LocationInfo file_0 268 49 268 55
  def loc_224 : location_info := LocationInfo file_0 268 70 268 76
  def loc_225 : location_info := LocationInfo file_0 268 70 268 76
  def loc_228 : location_info := LocationInfo file_0 268 20 268 25
  def loc_229 : location_info := LocationInfo file_0 268 20 268 25
  def loc_230 : location_info := LocationInfo file_0 268 21 268 25
  def loc_231 : location_info := LocationInfo file_0 268 21 268 25
  def loc_236 : location_info := LocationInfo file_0 287 4 287 53
  def loc_237 : location_info := LocationInfo file_0 288 4 289 33
  def loc_238 : location_info := LocationInfo file_0 290 4 290 53
  def loc_239 : location_info := LocationInfo file_0 291 4 291 36
  def loc_240 : location_info := LocationInfo file_0 292 4 292 18
  def loc_241 : location_info := LocationInfo file_0 294 4 295 26
  def loc_242 : location_info := LocationInfo file_0 297 4 297 16
  def loc_243 : location_info := LocationInfo file_0 298 4 298 13
  def loc_244 : location_info := LocationInfo file_0 298 11 298 12
  def loc_245 : location_info := LocationInfo file_0 297 4 297 9
  def loc_246 : location_info := LocationInfo file_0 297 5 297 9
  def loc_247 : location_info := LocationInfo file_0 297 5 297 9
  def loc_248 : location_info := LocationInfo file_0 297 12 297 15
  def loc_249 : location_info := LocationInfo file_0 297 12 297 15
  def loc_250 : location_info := LocationInfo file_0 295 8 295 26
  def loc_251 : location_info := LocationInfo file_0 295 15 295 25
  def loc_252 : location_info := LocationInfo file_0 295 15 295 18
  def loc_253 : location_info := LocationInfo file_0 295 15 295 18
  def loc_254 : location_info := LocationInfo file_0 295 22 295 25
  def loc_255 : location_info := LocationInfo file_0 295 22 295 25
  def loc_256 : location_info := LocationInfo file_0 294 4 295 26
  def loc_257 : location_info := LocationInfo file_0 294 8 294 26
  def loc_258 : location_info := LocationInfo file_0 294 8 294 21
  def loc_259 : location_info := LocationInfo file_0 294 8 294 21
  def loc_260 : location_info := LocationInfo file_0 294 22 294 25
  def loc_261 : location_info := LocationInfo file_0 294 22 294 25
  def loc_262 : location_info := LocationInfo file_0 292 4 292 7
  def loc_263 : location_info := LocationInfo file_0 292 4 292 18
  def loc_264 : location_info := LocationInfo file_0 292 4 292 18
  def loc_265 : location_info := LocationInfo file_0 292 4 292 7
  def loc_266 : location_info := LocationInfo file_0 292 11 292 17
  def loc_267 : location_info := LocationInfo file_0 292 11 292 14
  def loc_268 : location_info := LocationInfo file_0 292 11 292 14
  def loc_269 : location_info := LocationInfo file_0 292 15 292 16
  def loc_270 : location_info := LocationInfo file_0 291 4 291 7
  def loc_271 : location_info := LocationInfo file_0 291 4 291 36
  def loc_272 : location_info := LocationInfo file_0 291 4 291 36
  def loc_273 : location_info := LocationInfo file_0 291 4 291 7
  def loc_274 : location_info := LocationInfo file_0 291 11 291 35
  def loc_275 : location_info := LocationInfo file_0 291 11 291 21
  def loc_276 : location_info := LocationInfo file_0 291 11 291 21
  def loc_277 : location_info := LocationInfo file_0 291 22 291 28
  def loc_278 : location_info := LocationInfo file_0 291 22 291 25
  def loc_279 : location_info := LocationInfo file_0 291 22 291 25
  def loc_280 : location_info := LocationInfo file_0 291 26 291 27
  def loc_281 : location_info := LocationInfo file_0 291 30 291 34
  def loc_282 : location_info := LocationInfo file_0 291 30 291 34
  def loc_283 : location_info := LocationInfo file_0 290 4 290 7
  def loc_284 : location_info := LocationInfo file_0 290 4 290 53
  def loc_285 : location_info := LocationInfo file_0 290 4 290 53
  def loc_286 : location_info := LocationInfo file_0 290 4 290 7
  def loc_287 : location_info := LocationInfo file_0 290 11 290 52
  def loc_288 : location_info := LocationInfo file_0 290 11 290 15
  def loc_289 : location_info := LocationInfo file_0 290 11 290 15
  def loc_290 : location_info := LocationInfo file_0 290 18 290 52
  def loc_291 : location_info := LocationInfo file_0 290 19 290 33
  def loc_292 : location_info := LocationInfo file_0 290 19 290 26
  def loc_293 : location_info := LocationInfo file_0 290 19 290 26
  def loc_294 : location_info := LocationInfo file_0 290 27 290 29
  def loc_295 : location_info := LocationInfo file_0 290 31 290 32
  def loc_296 : location_info := LocationInfo file_0 290 36 290 51
  def loc_297 : location_info := LocationInfo file_0 290 36 290 43
  def loc_298 : location_info := LocationInfo file_0 290 36 290 43
  def loc_299 : location_info := LocationInfo file_0 290 44 290 46
  def loc_300 : location_info := LocationInfo file_0 290 48 290 50
  def loc_301 : location_info := LocationInfo file_0 288 15 289 32
  def loc_302 : location_info := LocationInfo file_0 288 15 288 32
  def loc_303 : location_info := LocationInfo file_0 288 16 288 21
  def loc_304 : location_info := LocationInfo file_0 288 16 288 21
  def loc_305 : location_info := LocationInfo file_0 288 25 288 31
  def loc_306 : location_info := LocationInfo file_0 288 25 288 27
  def loc_307 : location_info := LocationInfo file_0 288 30 288 31
  def loc_308 : location_info := LocationInfo file_0 288 35 288 36
  def loc_309 : location_info := LocationInfo file_0 289 31 289 32
  def loc_312 : location_info := LocationInfo file_0 287 33 287 52
  def loc_313 : location_info := LocationInfo file_0 287 33 287 48
  def loc_314 : location_info := LocationInfo file_0 287 33 287 48
  def loc_315 : location_info := LocationInfo file_0 287 49 287 51
  def loc_316 : location_info := LocationInfo file_0 287 49 287 51
  def loc_319 : location_info := LocationInfo file_0 287 20 287 25
  def loc_320 : location_info := LocationInfo file_0 287 20 287 25
  def loc_321 : location_info := LocationInfo file_0 287 21 287 25
  def loc_322 : location_info := LocationInfo file_0 287 21 287 25
  def loc_327 : location_info := LocationInfo file_0 325 4 325 40
  def loc_328 : location_info := LocationInfo file_0 326 4 326 31
  def loc_329 : location_info := LocationInfo file_0 327 4 327 54
  def loc_330 : location_info := LocationInfo file_0 328 4 328 15
  def loc_331 : location_info := LocationInfo file_0 329 4 330 29
  def loc_332 : location_info := LocationInfo file_0 331 4 332 19
  def loc_333 : location_info := LocationInfo file_0 333 4 340 5
  def loc_334 : location_info := LocationInfo file_0 341 4 341 42
  def loc_335 : location_info := LocationInfo file_0 342 4 342 42
  def loc_336 : location_info := LocationInfo file_0 343 4 343 20
  def loc_337 : location_info := LocationInfo file_0 344 4 344 22
  def loc_338 : location_info := LocationInfo file_0 345 4 345 13
  def loc_339 : location_info := LocationInfo file_0 345 11 345 12
  def loc_340 : location_info := LocationInfo file_0 344 4 344 14
  def loc_341 : location_info := LocationInfo file_0 344 4 344 8
  def loc_342 : location_info := LocationInfo file_0 344 4 344 8
  def loc_343 : location_info := LocationInfo file_0 344 17 344 21
  def loc_344 : location_info := LocationInfo file_0 344 17 344 21
  def loc_345 : location_info := LocationInfo file_0 343 4 343 8
  def loc_346 : location_info := LocationInfo file_0 343 4 343 20
  def loc_347 : location_info := LocationInfo file_0 343 4 343 20
  def loc_348 : location_info := LocationInfo file_0 343 4 343 8
  def loc_349 : location_info := LocationInfo file_0 343 12 343 19
  def loc_350 : location_info := LocationInfo file_0 343 12 343 15
  def loc_351 : location_info := LocationInfo file_0 343 12 343 15
  def loc_352 : location_info := LocationInfo file_0 343 16 343 18
  def loc_353 : location_info := LocationInfo file_0 342 4 342 8
  def loc_354 : location_info := LocationInfo file_0 342 4 342 42
  def loc_355 : location_info := LocationInfo file_0 342 4 342 42
  def loc_356 : location_info := LocationInfo file_0 342 4 342 8
  def loc_357 : location_info := LocationInfo file_0 342 12 342 41
  def loc_358 : location_info := LocationInfo file_0 342 12 342 22
  def loc_359 : location_info := LocationInfo file_0 342 12 342 22
  def loc_360 : location_info := LocationInfo file_0 342 23 342 36
  def loc_361 : location_info := LocationInfo file_0 342 23 342 30
  def loc_362 : location_info := LocationInfo file_0 342 23 342 30
  def loc_363 : location_info := LocationInfo file_0 342 31 342 32
  def loc_364 : location_info := LocationInfo file_0 342 34 342 35
  def loc_365 : location_info := LocationInfo file_0 342 38 342 40
  def loc_366 : location_info := LocationInfo file_0 342 38 342 40
  def loc_367 : location_info := LocationInfo file_0 341 4 341 8
  def loc_368 : location_info := LocationInfo file_0 341 4 341 42
  def loc_369 : location_info := LocationInfo file_0 341 4 341 42
  def loc_370 : location_info := LocationInfo file_0 341 4 341 8
  def loc_371 : location_info := LocationInfo file_0 341 12 341 41
  def loc_372 : location_info := LocationInfo file_0 341 12 341 22
  def loc_373 : location_info := LocationInfo file_0 341 12 341 22
  def loc_374 : location_info := LocationInfo file_0 341 23 341 36
  def loc_375 : location_info := LocationInfo file_0 341 23 341 30
  def loc_376 : location_info := LocationInfo file_0 341 23 341 30
  def loc_377 : location_info := LocationInfo file_0 341 31 341 32
  def loc_378 : location_info := LocationInfo file_0 341 34 341 35
  def loc_379 : location_info := LocationInfo file_0 341 38 341 40
  def loc_380 : location_info := LocationInfo file_0 341 38 341 40
  def loc_381 : location_info := LocationInfo file_0 333 23 338 5
  def loc_382 : location_info := LocationInfo file_0 334 8 335 23
  def loc_383 : location_info := LocationInfo file_0 336 8 337 23
  def loc_384 : location_info := LocationInfo file_0 337 12 337 23
  def loc_385 : location_info := LocationInfo file_0 337 19 337 22
  def loc_386 : location_info := LocationInfo file_0 337 20 337 22
  def loc_387 : location_info := LocationInfo file_0 336 8 337 23
  def loc_388 : location_info := LocationInfo file_0 336 12 336 18
  def loc_389 : location_info := LocationInfo file_0 336 12 336 18
  def loc_390 : location_info := LocationInfo file_0 335 12 335 23
  def loc_391 : location_info := LocationInfo file_0 335 19 335 22
  def loc_392 : location_info := LocationInfo file_0 335 20 335 22
  def loc_393 : location_info := LocationInfo file_0 334 8 335 23
  def loc_394 : location_info := LocationInfo file_0 334 12 334 25
  def loc_395 : location_info := LocationInfo file_0 334 12 334 16
  def loc_396 : location_info := LocationInfo file_0 334 12 334 16
  def loc_397 : location_info := LocationInfo file_0 334 19 334 25
  def loc_398 : location_info := LocationInfo file_0 334 19 334 22
  def loc_399 : location_info := LocationInfo file_0 334 19 334 22
  def loc_400 : location_info := LocationInfo file_0 334 23 334 24
  def loc_401 : location_info := LocationInfo file_0 338 11 340 5
  def loc_402 : location_info := LocationInfo file_0 339 8 339 24
  def loc_403 : location_info := LocationInfo file_0 339 8 339 12
  def loc_404 : location_info := LocationInfo file_0 339 8 339 24
  def loc_405 : location_info := LocationInfo file_0 339 8 339 24
  def loc_406 : location_info := LocationInfo file_0 339 8 339 12
  def loc_407 : location_info := LocationInfo file_0 339 16 339 23
  def loc_408 : location_info := LocationInfo file_0 339 16 339 19
  def loc_409 : location_info := LocationInfo file_0 339 16 339 19
  def loc_410 : location_info := LocationInfo file_0 339 20 339 22
  def loc_411 : location_info := LocationInfo file_0 333 8 333 21
  def loc_412 : location_info := LocationInfo file_0 333 8 333 12
  def loc_413 : location_info := LocationInfo file_0 333 8 333 12
  def loc_414 : location_info := LocationInfo file_0 333 15 333 21
  def loc_415 : location_info := LocationInfo file_0 333 15 333 18
  def loc_416 : location_info := LocationInfo file_0 333 15 333 18
  def loc_417 : location_info := LocationInfo file_0 333 19 333 20
  def loc_418 : location_info := LocationInfo file_0 332 8 332 19
  def loc_419 : location_info := LocationInfo file_0 332 15 332 18
  def loc_420 : location_info := LocationInfo file_0 332 16 332 18
  def loc_421 : location_info := LocationInfo file_0 331 4 332 19
  def loc_422 : location_info := LocationInfo file_0 331 8 331 24
  def loc_424 : location_info := LocationInfo file_0 331 9 331 24
  def loc_425 : location_info := LocationInfo file_0 331 10 331 14
  def loc_426 : location_info := LocationInfo file_0 331 10 331 14
  def loc_427 : location_info := LocationInfo file_0 331 17 331 23
  def loc_428 : location_info := LocationInfo file_0 331 17 331 20
  def loc_429 : location_info := LocationInfo file_0 331 17 331 20
  def loc_430 : location_info := LocationInfo file_0 331 21 331 22
  def loc_431 : location_info := LocationInfo file_0 329 13 330 28
  def loc_432 : location_info := LocationInfo file_0 329 13 329 28
  def loc_433 : location_info := LocationInfo file_0 329 14 329 18
  def loc_434 : location_info := LocationInfo file_0 329 14 329 18
  def loc_435 : location_info := LocationInfo file_0 329 21 329 27
  def loc_436 : location_info := LocationInfo file_0 329 21 329 24
  def loc_437 : location_info := LocationInfo file_0 329 21 329 24
  def loc_438 : location_info := LocationInfo file_0 329 25 329 26
  def loc_439 : location_info := LocationInfo file_0 329 31 329 32
  def loc_440 : location_info := LocationInfo file_0 330 27 330 28
  def loc_443 : location_info := LocationInfo file_0 328 13 328 14
  def loc_446 : location_info := LocationInfo file_0 327 21 327 53
  def loc_447 : location_info := LocationInfo file_0 327 21 327 31
  def loc_448 : location_info := LocationInfo file_0 327 21 327 31
  def loc_449 : location_info := LocationInfo file_0 327 32 327 45
  def loc_450 : location_info := LocationInfo file_0 327 32 327 39
  def loc_451 : location_info := LocationInfo file_0 327 32 327 39
  def loc_452 : location_info := LocationInfo file_0 327 40 327 41
  def loc_453 : location_info := LocationInfo file_0 327 43 327 44
  def loc_454 : location_info := LocationInfo file_0 327 47 327 52
  def loc_455 : location_info := LocationInfo file_0 327 47 327 52
  def loc_458 : location_info := LocationInfo file_0 326 16 326 30
  def loc_459 : location_info := LocationInfo file_0 326 16 326 22
  def loc_460 : location_info := LocationInfo file_0 326 16 326 22
  def loc_461 : location_info := LocationInfo file_0 326 25 326 26
  def loc_462 : location_info := LocationInfo file_0 326 29 326 30
  def loc_465 : location_info := LocationInfo file_0 325 19 325 39
  def loc_466 : location_info := LocationInfo file_0 325 19 325 20
  def loc_467 : location_info := LocationInfo file_0 325 24 325 39
  def loc_468 : location_info := LocationInfo file_0 325 25 325 29
  def loc_469 : location_info := LocationInfo file_0 325 25 325 29
  def loc_470 : location_info := LocationInfo file_0 325 32 325 38
  def loc_471 : location_info := LocationInfo file_0 325 32 325 35
  def loc_472 : location_info := LocationInfo file_0 325 32 325 35
  def loc_473 : location_info := LocationInfo file_0 325 36 325 37

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [kvm_pgtable_mm_ops]. -/
  def struct_kvm_pgtable_mm_ops : struct_layout := {
    sl_members := [
      (some "virt_to_phys", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [hyp_map_data]. -/
  def struct_hyp_map_data : struct_layout := {
    sl_members := [
      (some "phys", it_layout u64),
      (some "attr", it_layout u64),
      (some "mm_ops", void*)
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

  /- Definition of function [BIT]. -/
  def impl_BIT : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 ((LocInfoE loc_13 (i2v 1 u64)) <<{IntOp u64, IntOp u64} (LocInfoE loc_14 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_14 (use{IntOp i32} (LocInfoE loc_15 ("i"))))))))
      ]> ∅
    )
  }

  /- Definition of function [GENMASK]. -/
  def impl_GENMASK : function := {
    f_args := [
      ("h", it_layout i32),
      ("l", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_18 ;
        Return (LocInfoE loc_19 ((LocInfoE loc_20 ((LocInfoE loc_21 ((LocInfoE loc_22 (UnOp NotIntOp (IntOp u64) (LocInfoE loc_23 (i2v 0 u64)))) -{IntOp u64, IntOp u64} (LocInfoE loc_24 ((LocInfoE loc_25 (i2v 1 u64)) <<{IntOp u64, IntOp u64} (LocInfoE loc_26 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_26 (use{IntOp i32} (LocInfoE loc_27 ("l")))))))))) +{IntOp u64, IntOp u64} (LocInfoE loc_28 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_28 (i2v 1 i32)))))) &{IntOp u64, IntOp u64} (LocInfoE loc_29 ((LocInfoE loc_30 (UnOp NotIntOp (IntOp u64) (LocInfoE loc_31 (i2v 0 u64)))) >>{IntOp u64, IntOp u64} (LocInfoE loc_32 (UnOp (CastOp <| IntOp u64) (IntOp size_t) (LocInfoE loc_32 ((LocInfoE loc_33 ((LocInfoE loc_34 ((LocInfoE loc_35 (i2v (it_layout i64).ly_size size_t)) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_36 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_36 (i2v 8 i32)))))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_37 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_37 (i2v 1 i32)))))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_38 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_38 (use{IntOp i32} (LocInfoE loc_39 ("h"))))))))))))))
      ]> ∅
    )
  }

  /- Definition of function [FIELD_GET]. -/
  def impl_FIELD_GET (global___builtin_ffsll : loc): function := {
    f_args := [
      ("_mask", it_layout u64),
      ("_reg", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_42 ;
        Return (LocInfoE loc_43 ((LocInfoE loc_44 ((LocInfoE loc_45 (use{IntOp u64} (LocInfoE loc_46 ("_reg")))) &{IntOp u64, IntOp u64} (LocInfoE loc_47 (use{IntOp u64} (LocInfoE loc_48 ("_mask")))))) >>{IntOp u64, IntOp u64} (LocInfoE loc_49 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_49 ((LocInfoE loc_50 (Call (LocInfoE loc_52 (global___builtin_ffsll)) [ LocInfoE loc_53 (use{IntOp u64} (LocInfoE loc_54 ("_mask"))) ])) -{IntOp i32, IntOp i32} (LocInfoE loc_55 (i2v 1 i32))))))))
      ]> ∅
    )
  }

  /- Definition of function [FIELD_PREP]. -/
  def impl_FIELD_PREP (global___builtin_ffsll : loc): function := {
    f_args := [
      ("_mask", it_layout u64),
      ("_val", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_58 ;
        Return (LocInfoE loc_59 ((LocInfoE loc_60 ((LocInfoE loc_61 (use{IntOp u64} (LocInfoE loc_62 ("_val")))) <<{IntOp u64, IntOp u64} (LocInfoE loc_63 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_63 ((LocInfoE loc_64 (Call (LocInfoE loc_66 (global___builtin_ffsll)) [ LocInfoE loc_67 (use{IntOp u64} (LocInfoE loc_68 ("_mask"))) ])) -{IntOp i32, IntOp i32} (LocInfoE loc_69 (i2v 1 i32)))))))) &{IntOp u64, IntOp u64} (LocInfoE loc_70 (use{IntOp u64} (LocInfoE loc_71 ("_mask"))))))
      ]> ∅
    )
  }

  /- Definition of function [kvm_pte_valid]. -/
  def impl_kvm_pte_valid (global_BIT : loc): function := {
    f_args := [
      ("pte", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_74 ;
        Return (LocInfoE loc_75 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_75 ((LocInfoE loc_76 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_76 (i2v 0 i32)))) !={IntOp u64, IntOp u64, i32} (LocInfoE loc_77 ((LocInfoE loc_78 (use{IntOp u64} (LocInfoE loc_79 ("pte")))) &{IntOp u64, IntOp u64} (LocInfoE loc_80 (Call (LocInfoE loc_82 (global_BIT)) [ LocInfoE loc_83 (i2v 0 i32) ]))))))))
      ]> ∅
    )
  }

  /- Definition of function [kvm_pte_table]. -/
  def impl_kvm_pte_table (global_BIT global_FIELD_GET global_kvm_pte_valid : loc): function := {
    f_args := [
      ("pte", it_layout u64),
      ("level", it_layout u32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_113 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_113 ((LocInfoE loc_114 (use{IntOp u32} (LocInfoE loc_115 ("level")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_116 ((LocInfoE loc_117 (i2v 4 u32)) -{IntOp u32, IntOp u32} (LocInfoE loc_118 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_118 (i2v 1 i32)))))))
        then
        locinfo: loc_110 ;
          Goto "#5"
        else
        locinfo: loc_103 ;
          Goto "#6"
      ]> (
      <[ "#1" :=
        locinfo: loc_103 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_103 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_105 (UnOp (CastOp <| IntOp i32) (BoolOp) (LocInfoE loc_105 (Call (LocInfoE loc_107 (global_kvm_pte_valid)) [ LocInfoE loc_108 (use{IntOp u64} (LocInfoE loc_109 ("pte"))) ])))))
        then
        locinfo: loc_100 ;
          Goto "#3"
        else
        locinfo: loc_88 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_88 ;
        Return (LocInfoE loc_89 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_89 ((LocInfoE loc_90 (Call (LocInfoE loc_92 (global_FIELD_GET)) [ LocInfoE loc_93 (Call (LocInfoE loc_95 (global_BIT)) [ LocInfoE loc_96 (i2v 1 i32) ]) ,
               LocInfoE loc_97 (use{IntOp u64} (LocInfoE loc_98 ("pte"))) ])) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_99 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_99 (i2v 1 i32))))))))
      ]> (
      <[ "#3" :=
        locinfo: loc_100 ;
        Return (LocInfoE loc_101 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_101 (i2v 0 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_88 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_110 ;
        Return (LocInfoE loc_111 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_111 (i2v 0 i32))))
      ]> (
      <[ "#6" :=
        locinfo: loc_103 ;
        Goto "#1"
      ]> ∅))))))
    )
  }

  /- Definition of function [kvm_set_invalid_pte]. -/
  def impl_kvm_set_invalid_pte (global_BIT : loc): function := {
    f_args := [
      ("ptep", void*)
    ],
    f_local_vars := [
      ("pte", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "pte" <-{ IntOp u64 }
          LocInfoE loc_134 (use{IntOp u64} (LocInfoE loc_136 (!{PtrOp} (LocInfoE loc_137 ("ptep"))))) ;
        locinfo: loc_122 ;
        LocInfoE loc_124 (!{PtrOp} (LocInfoE loc_125 ("ptep"))) <-{ IntOp u64 }
          LocInfoE loc_126 ((LocInfoE loc_127 (use{IntOp u64} (LocInfoE loc_128 ("pte")))) &{IntOp u64, IntOp u64} (LocInfoE loc_129 (UnOp NotIntOp (IntOp u64) (LocInfoE loc_130 (Call (LocInfoE loc_132 (global_BIT)) [ LocInfoE loc_133 (i2v 0 i32) ]))))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [kvm_phys_to_pte]. -/
  def impl_kvm_phys_to_pte (global_FIELD_PREP global_GENMASK : loc): function := {
    f_args := [
      ("pa", it_layout u64)
    ],
    f_local_vars := [
      ("pte", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "pte" <-{ IntOp u64 }
          LocInfoE loc_168 ((LocInfoE loc_169 (use{IntOp u64} (LocInfoE loc_170 ("pa")))) &{IntOp u64, IntOp u64} (LocInfoE loc_171 (Call (LocInfoE loc_173 (global_GENMASK)) [ LocInfoE loc_174 (i2v 47 i32) ,
          LocInfoE loc_175 (i2v 12 i32) ]))) ;
        locinfo: loc_165 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_165 ((LocInfoE loc_166 (i2v 12 i32)) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_167 (i2v 16 i32)))
        then
        locinfo: loc_147 ;
          Goto "#2"
        else
        locinfo: loc_144 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_144 ;
        Return (LocInfoE loc_145 (use{IntOp u64} (LocInfoE loc_146 ("pte"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_147 ;
        LocInfoE loc_148 ("pte") <-{ IntOp u64 }
          LocInfoE loc_149 ((LocInfoE loc_150 (use{IntOp u64} (LocInfoE loc_151 ("pte")))) |{IntOp u64, IntOp u64} (LocInfoE loc_152 (Call (LocInfoE loc_154 (global_FIELD_PREP)) [ LocInfoE loc_155 (Call (LocInfoE loc_157 (global_GENMASK)) [ LocInfoE loc_158 (i2v 15 i32) ,
          LocInfoE loc_159 (i2v 12 i32) ]) ,
          LocInfoE loc_160 ((LocInfoE loc_161 (use{IntOp u64} (LocInfoE loc_162 ("pa")))) >>{IntOp u64, IntOp u64} (LocInfoE loc_163 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_163 (i2v 48 i32))))) ]))) ;
        locinfo: loc_144 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_144 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [kvm_set_table_pte]. -/
  def impl_kvm_set_table_pte (global_BIT global_FIELD_PREP global_kvm_phys_to_pte global_kvm_pte_valid : loc): function := {
    f_args := [
      ("ptep", void*),
      ("childp", void*),
      ("mm_ops", void*)
    ],
    f_local_vars := [
      ("old", it_layout u64),
      ("pte", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "old" <-{ IntOp u64 }
          LocInfoE loc_228 (use{IntOp u64} (LocInfoE loc_230 (!{PtrOp} (LocInfoE loc_231 ("ptep"))))) ;
        "pte" <-{ IntOp u64 }
          LocInfoE loc_215 (Call (LocInfoE loc_217 (global_kvm_phys_to_pte)) [ LocInfoE loc_218 (Call (LocInfoE loc_220 (use{PtrOp} (LocInfoE loc_221 ((LocInfoE loc_222 (!{PtrOp} (LocInfoE loc_223 ("mm_ops")))) at{struct_kvm_pgtable_mm_ops} "virt_to_phys")))) [ LocInfoE loc_224 (use{PtrOp} (LocInfoE loc_225 ("childp"))) ]) ]) ;
        locinfo: loc_181 ;
        LocInfoE loc_203 ("pte") <-{ IntOp u64 }
          LocInfoE loc_204 ((LocInfoE loc_205 (use{IntOp u64} (LocInfoE loc_206 ("pte")))) |{IntOp u64, IntOp u64} (LocInfoE loc_207 (Call (LocInfoE loc_209 (global_FIELD_PREP)) [ LocInfoE loc_210 (Call (LocInfoE loc_212 (global_BIT)) [ LocInfoE loc_213 (i2v 1 i32) ]) ,
          LocInfoE loc_214 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_214 (i2v 1 i32))) ]))) ;
        locinfo: loc_182 ;
        LocInfoE loc_195 ("pte") <-{ IntOp u64 }
          LocInfoE loc_196 ((LocInfoE loc_197 (use{IntOp u64} (LocInfoE loc_198 ("pte")))) |{IntOp u64, IntOp u64} (LocInfoE loc_199 (Call (LocInfoE loc_201 (global_BIT)) [ LocInfoE loc_202 (i2v 0 i32) ]))) ;
        locinfo: loc_183 ;
        assert{BoolOp}: (LocInfoE loc_190 (Call (LocInfoE loc_192 (global_kvm_pte_valid)) [ LocInfoE loc_193 (use{IntOp u64} (LocInfoE loc_194 ("old"))) ])) ;
        locinfo: loc_184 ;
        LocInfoE loc_186 (!{PtrOp} (LocInfoE loc_187 ("ptep"))) <-{ IntOp u64 }
          LocInfoE loc_188 (use{IntOp u64} (LocInfoE loc_189 ("pte"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [kvm_set_valid_leaf_pte]. -/
  def impl_kvm_set_valid_leaf_pte (global_BIT global_FIELD_PREP global_GENMASK global_kvm_phys_to_pte global_kvm_pte_valid : loc): function := {
    f_args := [
      ("ptep", void*),
      ("pa", it_layout u64),
      ("attr", it_layout u64),
      ("level", it_layout u32)
    ],
    f_local_vars := [
      ("old", it_layout u64),
      ("type", it_layout u64),
      ("pte", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "old" <-{ IntOp u64 }
          LocInfoE loc_319 (use{IntOp u64} (LocInfoE loc_321 (!{PtrOp} (LocInfoE loc_322 ("ptep"))))) ;
        "pte" <-{ IntOp u64 }
          LocInfoE loc_312 (Call (LocInfoE loc_314 (global_kvm_phys_to_pte)) [ LocInfoE loc_315 (use{IntOp u64} (LocInfoE loc_316 ("pa"))) ]) ;
        "type" <-{ IntOp u64 }
          LocInfoE loc_301 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_301 (IfE
          (IntOp i32)
          (LocInfoE loc_302 ((LocInfoE loc_303 (use{IntOp u32} (LocInfoE loc_304 ("level")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_305 ((LocInfoE loc_306 (i2v 4 u32)) -{IntOp u32, IntOp u32} (LocInfoE loc_307 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_307 (i2v 1 i32))))))))
          (LocInfoE loc_308 (i2v 1 i32)) (LocInfoE loc_309 (i2v 0 i32))))) ;
        locinfo: loc_238 ;
        LocInfoE loc_283 ("pte") <-{ IntOp u64 }
          LocInfoE loc_284 ((LocInfoE loc_285 (use{IntOp u64} (LocInfoE loc_286 ("pte")))) |{IntOp u64, IntOp u64} (LocInfoE loc_287 ((LocInfoE loc_288 (use{IntOp u64} (LocInfoE loc_289 ("attr")))) &{IntOp u64, IntOp u64} (LocInfoE loc_290 ((LocInfoE loc_291 (Call (LocInfoE loc_293 (global_GENMASK)) [ LocInfoE loc_294 (i2v 11 i32) ,
          LocInfoE loc_295 (i2v 2 i32) ])) |{IntOp u64, IntOp u64} (LocInfoE loc_296 (Call (LocInfoE loc_298 (global_GENMASK)) [ LocInfoE loc_299 (i2v 63 i32) ,
          LocInfoE loc_300 (i2v 51 i32) ]))))))) ;
        locinfo: loc_239 ;
        LocInfoE loc_270 ("pte") <-{ IntOp u64 }
          LocInfoE loc_271 ((LocInfoE loc_272 (use{IntOp u64} (LocInfoE loc_273 ("pte")))) |{IntOp u64, IntOp u64} (LocInfoE loc_274 (Call (LocInfoE loc_276 (global_FIELD_PREP)) [ LocInfoE loc_277 (Call (LocInfoE loc_279 (global_BIT)) [ LocInfoE loc_280 (i2v 1 i32) ]) ,
          LocInfoE loc_281 (use{IntOp u64} (LocInfoE loc_282 ("type"))) ]))) ;
        locinfo: loc_240 ;
        LocInfoE loc_262 ("pte") <-{ IntOp u64 }
          LocInfoE loc_263 ((LocInfoE loc_264 (use{IntOp u64} (LocInfoE loc_265 ("pte")))) |{IntOp u64, IntOp u64} (LocInfoE loc_266 (Call (LocInfoE loc_268 (global_BIT)) [ LocInfoE loc_269 (i2v 0 i32) ]))) ;
        locinfo: loc_257 ;
        if{BoolOp, some "#1"}: LocInfoE loc_257 (Call (LocInfoE loc_259 (global_kvm_pte_valid)) [ LocInfoE loc_260 (use{IntOp u64} (LocInfoE loc_261 ("old"))) ])
        then
        locinfo: loc_250 ;
          Goto "#2"
        else
        locinfo: loc_242 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_242 ;
        LocInfoE loc_246 (!{PtrOp} (LocInfoE loc_247 ("ptep"))) <-{ IntOp u64 }
          LocInfoE loc_248 (use{IntOp u64} (LocInfoE loc_249 ("pte"))) ;
        locinfo: loc_243 ;
        Return (LocInfoE loc_244 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_244 (i2v 1 i32))))
      ]> (
      <[ "#2" :=
        locinfo: loc_250 ;
        Return (LocInfoE loc_251 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_251 ((LocInfoE loc_252 (use{IntOp u64} (LocInfoE loc_253 ("old")))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_254 (use{IntOp u64} (LocInfoE loc_255 ("pte"))))))))
      ]> (
      <[ "#3" :=
        locinfo: loc_242 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [hyp_map_set_prot_attr]. -/
  def impl_hyp_map_set_prot_attr (global_BIT global_FIELD_PREP global_GENMASK : loc): function := {
    f_args := [
      ("prot", it_layout u64),
      ("data", void*)
    ],
    f_local_vars := [
      ("mtype", it_layout u32),
      ("sh", it_layout u32),
      ("ap", it_layout u32),
      ("attr", it_layout u64),
      ("device", bool_layout)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "device" <-{ BoolOp }
          LocInfoE loc_465 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_465 ((LocInfoE loc_466 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_466 (i2v 0 i32)))) !={IntOp u64, IntOp u64, i32} (LocInfoE loc_467 ((LocInfoE loc_468 (use{IntOp u64} (LocInfoE loc_469 ("prot")))) &{IntOp u64, IntOp u64} (LocInfoE loc_470 (Call (LocInfoE loc_472 (global_BIT)) [ LocInfoE loc_473 (i2v 3 i32) ]))))))) ;
        "mtype" <-{ IntOp u32 }
          LocInfoE loc_458 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_458 (IfE
          (BoolOp)
          (LocInfoE loc_459 (use{BoolOp} (LocInfoE loc_460 ("device"))))
          (LocInfoE loc_461 (i2v 5 i32)) (LocInfoE loc_462 (i2v 0 i32))))) ;
        "attr" <-{ IntOp u64 }
          LocInfoE loc_446 (Call (LocInfoE loc_448 (global_FIELD_PREP)) [ LocInfoE loc_449 (Call (LocInfoE loc_451 (global_GENMASK)) [ LocInfoE loc_452 (i2v 4 i32) ,
          LocInfoE loc_453 (i2v 2 i32) ]) ,
          LocInfoE loc_454 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_454 (use{IntOp u32} (LocInfoE loc_455 ("mtype"))))) ]) ;
        "sh" <-{ IntOp u32 }
          LocInfoE loc_443 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_443 (i2v 3 i32))) ;
        "ap" <-{ IntOp u32 }
          LocInfoE loc_431 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_431 (IfE
          (IntOp u64)
          (LocInfoE loc_432 ((LocInfoE loc_433 (use{IntOp u64} (LocInfoE loc_434 ("prot")))) &{IntOp u64, IntOp u64} (LocInfoE loc_435 (Call (LocInfoE loc_437 (global_BIT)) [ LocInfoE loc_438 (i2v 1 i32) ]))))
          (LocInfoE loc_439 (i2v 1 i32)) (LocInfoE loc_440 (i2v 3 i32))))) ;
        locinfo: loc_422 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_422 ((UnOp (CastOp <| IntOp u64) (IntOp i32) (i2v 0 i32)) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_424 ((LocInfoE loc_425 (use{IntOp u64} (LocInfoE loc_426 ("prot")))) &{IntOp u64, IntOp u64} (LocInfoE loc_427 (Call (LocInfoE loc_429 (global_BIT)) [ LocInfoE loc_430 (i2v 2 i32) ])))))
        then
        locinfo: loc_418 ;
          Goto "#10"
        else
        locinfo: loc_411 ;
          Goto "#11"
      ]> (
      <[ "#1" :=
        locinfo: loc_411 ;
        if{IntOp u64, some "#2"}: LocInfoE loc_411 ((LocInfoE loc_412 (use{IntOp u64} (LocInfoE loc_413 ("prot")))) &{IntOp u64, IntOp u64} (LocInfoE loc_414 (Call (LocInfoE loc_416 (global_BIT)) [ LocInfoE loc_417 (i2v 0 i32) ])))
        then
        locinfo: loc_394 ;
          Goto "#3"
        else
        locinfo: loc_402 ;
          Goto "#9"
      ]> (
      <[ "#10" :=
        locinfo: loc_418 ;
        Return (LocInfoE loc_419 (UnOp NegOp (IntOp i32) (LocInfoE loc_420 (i2v 22 i32))))
      ]> (
      <[ "#11" :=
        locinfo: loc_411 ;
        Goto "#1"
      ]> (
      <[ "#2" :=
        locinfo: loc_334 ;
        LocInfoE loc_367 ("attr") <-{ IntOp u64 }
          LocInfoE loc_368 ((LocInfoE loc_369 (use{IntOp u64} (LocInfoE loc_370 ("attr")))) |{IntOp u64, IntOp u64} (LocInfoE loc_371 (Call (LocInfoE loc_373 (global_FIELD_PREP)) [ LocInfoE loc_374 (Call (LocInfoE loc_376 (global_GENMASK)) [ LocInfoE loc_377 (i2v 7 i32) ,
          LocInfoE loc_378 (i2v 6 i32) ]) ,
          LocInfoE loc_379 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_379 (use{IntOp u32} (LocInfoE loc_380 ("ap"))))) ]))) ;
        locinfo: loc_335 ;
        LocInfoE loc_353 ("attr") <-{ IntOp u64 }
          LocInfoE loc_354 ((LocInfoE loc_355 (use{IntOp u64} (LocInfoE loc_356 ("attr")))) |{IntOp u64, IntOp u64} (LocInfoE loc_357 (Call (LocInfoE loc_359 (global_FIELD_PREP)) [ LocInfoE loc_360 (Call (LocInfoE loc_362 (global_GENMASK)) [ LocInfoE loc_363 (i2v 9 i32) ,
          LocInfoE loc_364 (i2v 8 i32) ]) ,
          LocInfoE loc_365 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_365 (use{IntOp u32} (LocInfoE loc_366 ("sh"))))) ]))) ;
        locinfo: loc_336 ;
        LocInfoE loc_345 ("attr") <-{ IntOp u64 }
          LocInfoE loc_346 ((LocInfoE loc_347 (use{IntOp u64} (LocInfoE loc_348 ("attr")))) |{IntOp u64, IntOp u64} (LocInfoE loc_349 (Call (LocInfoE loc_351 (global_BIT)) [ LocInfoE loc_352 (i2v 10 i32) ]))) ;
        locinfo: loc_337 ;
        LocInfoE loc_340 ((LocInfoE loc_341 (!{PtrOp} (LocInfoE loc_342 ("data")))) at{struct_hyp_map_data} "attr") <-{ IntOp u64 }
          LocInfoE loc_343 (use{IntOp u64} (LocInfoE loc_344 ("attr"))) ;
        locinfo: loc_338 ;
        Return (LocInfoE loc_339 (i2v 0 i32))
      ]> (
      <[ "#3" :=
        locinfo: loc_394 ;
        if{IntOp u64, some "#4"}: LocInfoE loc_394 ((LocInfoE loc_395 (use{IntOp u64} (LocInfoE loc_396 ("prot")))) &{IntOp u64, IntOp u64} (LocInfoE loc_397 (Call (LocInfoE loc_399 (global_BIT)) [ LocInfoE loc_400 (i2v 1 i32) ])))
        then
        locinfo: loc_390 ;
          Goto "#7"
        else
        locinfo: loc_388 ;
          Goto "#8"
      ]> (
      <[ "#4" :=
        locinfo: loc_388 ;
        if{BoolOp, none}: LocInfoE loc_388 (use{BoolOp} (LocInfoE loc_389 ("device")))
        then
        locinfo: loc_384 ;
          Goto "#5"
        else
        locinfo: loc_334 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_384 ;
        Return (LocInfoE loc_385 (UnOp NegOp (IntOp i32) (LocInfoE loc_386 (i2v 22 i32))))
      ]> (
      <[ "#6" :=
        locinfo: loc_334 ;
        Goto "#2"
      ]> (
      <[ "#7" :=
        locinfo: loc_390 ;
        Return (LocInfoE loc_391 (UnOp NegOp (IntOp i32) (LocInfoE loc_392 (i2v 22 i32))))
      ]> (
      <[ "#8" :=
        locinfo: loc_388 ;
        Goto "#4"
      ]> (
      <[ "#9" :=
        locinfo: loc_402 ;
        LocInfoE loc_403 ("attr") <-{ IntOp u64 }
          LocInfoE loc_404 ((LocInfoE loc_405 (use{IntOp u64} (LocInfoE loc_406 ("attr")))) |{IntOp u64, IntOp u64} (LocInfoE loc_407 (Call (LocInfoE loc_409 (global_BIT)) [ LocInfoE loc_410 (i2v 54 i32) ]))) ;
        locinfo: loc_334 ;
        Goto "#2"
      ]> ∅)))))))))))
    )
  }
end code
end RefinedCExamples.linux.casestudies.pgtable.generated_code
