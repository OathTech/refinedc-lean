import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.mutable_map.generated_code
/- Generated from [examples/mutable_map.c]. -/
section code
  def file_0 : String := "include/assume.h"
  def file_1 : String := "include/refinedc_malloc.h"
  def file_2 : String := "examples/mutable_map.c"
  def file_3 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_3 66 2 66 47
  def loc_3 : location_info := LocationInfo file_3 66 9 66 46
  def loc_4 : location_info := LocationInfo file_3 66 9 66 32
  def loc_5 : location_info := LocationInfo file_3 66 33 66 37
  def loc_6 : location_info := LocationInfo file_3 66 33 66 37
  def loc_7 : location_info := LocationInfo file_3 66 39 66 45
  def loc_8 : location_info := LocationInfo file_3 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 14 2 14 12
  def loc_12 : location_info := LocationInfo file_0 19 2 19 11
  def loc_13 : location_info := LocationInfo file_0 19 9 19 10
  def loc_14 : location_info := LocationInfo file_0 14 10 14 12
  def loc_15 : location_info := LocationInfo file_0 14 8 14 9
  def loc_18 : location_info := LocationInfo file_1 38 2 38 23
  def loc_19 : location_info := LocationInfo file_1 39 2 39 42
  def loc_20 : location_info := LocationInfo file_1 40 2 40 11
  def loc_21 : location_info := LocationInfo file_1 40 9 40 10
  def loc_22 : location_info := LocationInfo file_1 40 9 40 10
  def loc_23 : location_info := LocationInfo file_1 39 26 39 42
  def loc_24 : location_info := LocationInfo file_1 39 28 39 40
  def loc_25 : location_info := LocationInfo file_1 39 28 39 37
  def loc_26 : location_info := LocationInfo file_1 39 28 39 37
  def loc_27 : location_info := LocationInfo file_1 39 2 39 42
  def loc_28 : location_info := LocationInfo file_1 39 5 39 24
  def loc_29 : location_info := LocationInfo file_1 39 5 39 6
  def loc_30 : location_info := LocationInfo file_1 39 5 39 6
  def loc_31 : location_info := LocationInfo file_1 39 10 39 24
  def loc_32 : location_info := LocationInfo file_1 38 12 38 22
  def loc_33 : location_info := LocationInfo file_1 38 12 38 18
  def loc_34 : location_info := LocationInfo file_1 38 12 38 18
  def loc_35 : location_info := LocationInfo file_1 38 19 38 21
  def loc_36 : location_info := LocationInfo file_1 38 19 38 21
  def loc_41 : location_info := LocationInfo file_2 246 2 248 3
  def loc_42 : location_info := LocationInfo file_2 250 2 250 89
  def loc_43 : location_info := LocationInfo file_2 252 2 252 27
  def loc_44 : location_info := LocationInfo file_2 253 2 253 33
  def loc_45 : location_info := LocationInfo file_2 255 2 255 25
  def loc_46 : location_info := LocationInfo file_2 263 2 268 3
  def loc_47 : location_info := LocationInfo file_2 263 6 263 19
  def loc_48 : location_info := LocationInfo file_2 263 2 268 3
  def loc_49 : location_info := LocationInfo file_2 269 2 269 17
  def loc_50 : location_info := LocationInfo file_2 270 2 270 10
  def loc_51 : location_info := LocationInfo file_2 270 2 270 4
  def loc_52 : location_info := LocationInfo file_2 270 3 270 4
  def loc_53 : location_info := LocationInfo file_2 270 3 270 4
  def loc_54 : location_info := LocationInfo file_2 270 7 270 9
  def loc_55 : location_info := LocationInfo file_2 270 7 270 9
  def loc_56 : location_info := LocationInfo file_2 269 2 269 6
  def loc_57 : location_info := LocationInfo file_2 269 2 269 6
  def loc_58 : location_info := LocationInfo file_2 269 7 269 15
  def loc_59 : location_info := LocationInfo file_2 269 7 269 15
  def loc_60 : location_info := LocationInfo file_2 269 7 269 8
  def loc_61 : location_info := LocationInfo file_2 269 7 269 8
  def loc_62 : location_info := LocationInfo file_2 263 43 268 3
  def loc_63 : location_info := LocationInfo file_2 264 4 266 5
  def loc_64 : location_info := LocationInfo file_2 267 4 267 17
  def loc_65 : location_info := LocationInfo file_2 267 17 267 25
  def loc_66 : location_info := LocationInfo file_2 263 2 268 3
  def loc_68 : location_info := LocationInfo file_2 263 35 263 36
  def loc_71 : location_info := LocationInfo file_2 263 35 263 36
  def loc_72 : location_info := LocationInfo file_2 263 40 263 41
  def loc_73 : location_info := LocationInfo file_2 267 4 267 16
  def loc_74 : location_info := LocationInfo file_2 267 5 267 16
  def loc_75 : location_info := LocationInfo file_2 267 6 267 8
  def loc_76 : location_info := LocationInfo file_2 264 42 266 5
  def loc_77 : location_info := LocationInfo file_2 265 6 265 80
  def loc_78 : location_info := LocationInfo file_2 265 6 265 16
  def loc_79 : location_info := LocationInfo file_2 265 6 265 16
  def loc_80 : location_info := LocationInfo file_2 265 17 265 20
  def loc_81 : location_info := LocationInfo file_2 265 18 265 20
  def loc_82 : location_info := LocationInfo file_2 265 22 265 48
  def loc_83 : location_info := LocationInfo file_2 265 22 265 48
  def loc_84 : location_info := LocationInfo file_2 265 22 265 44
  def loc_85 : location_info := LocationInfo file_2 265 22 265 38
  def loc_86 : location_info := LocationInfo file_2 265 22 265 36
  def loc_87 : location_info := LocationInfo file_2 265 22 265 36
  def loc_88 : location_info := LocationInfo file_2 265 22 265 33
  def loc_89 : location_info := LocationInfo file_2 265 22 265 33
  def loc_90 : location_info := LocationInfo file_2 265 24 265 32
  def loc_91 : location_info := LocationInfo file_2 265 24 265 32
  def loc_92 : location_info := LocationInfo file_2 265 24 265 25
  def loc_93 : location_info := LocationInfo file_2 265 24 265 25
  def loc_94 : location_info := LocationInfo file_2 265 34 265 35
  def loc_95 : location_info := LocationInfo file_2 265 34 265 35
  def loc_96 : location_info := LocationInfo file_2 265 50 265 78
  def loc_97 : location_info := LocationInfo file_2 265 50 265 78
  def loc_98 : location_info := LocationInfo file_2 265 50 265 72
  def loc_99 : location_info := LocationInfo file_2 265 50 265 66
  def loc_100 : location_info := LocationInfo file_2 265 50 265 64
  def loc_101 : location_info := LocationInfo file_2 265 50 265 64
  def loc_102 : location_info := LocationInfo file_2 265 50 265 61
  def loc_103 : location_info := LocationInfo file_2 265 50 265 61
  def loc_104 : location_info := LocationInfo file_2 265 52 265 60
  def loc_105 : location_info := LocationInfo file_2 265 52 265 60
  def loc_106 : location_info := LocationInfo file_2 265 52 265 53
  def loc_107 : location_info := LocationInfo file_2 265 52 265 53
  def loc_108 : location_info := LocationInfo file_2 265 62 265 63
  def loc_109 : location_info := LocationInfo file_2 265 62 265 63
  def loc_110 : location_info := LocationInfo file_2 264 4 266 5
  def loc_111 : location_info := LocationInfo file_2 264 7 264 40
  def loc_112 : location_info := LocationInfo file_2 264 7 264 25
  def loc_113 : location_info := LocationInfo file_2 264 7 264 25
  def loc_114 : location_info := LocationInfo file_2 264 7 264 21
  def loc_115 : location_info := LocationInfo file_2 264 7 264 21
  def loc_116 : location_info := LocationInfo file_2 264 7 264 18
  def loc_117 : location_info := LocationInfo file_2 264 7 264 18
  def loc_118 : location_info := LocationInfo file_2 264 9 264 17
  def loc_119 : location_info := LocationInfo file_2 264 9 264 17
  def loc_120 : location_info := LocationInfo file_2 264 9 264 10
  def loc_121 : location_info := LocationInfo file_2 264 9 264 10
  def loc_122 : location_info := LocationInfo file_2 264 19 264 20
  def loc_123 : location_info := LocationInfo file_2 264 19 264 20
  def loc_124 : location_info := LocationInfo file_2 264 29 264 40
  def loc_125 : location_info := LocationInfo file_2 264 38 264 39
  def loc_126 : location_info := LocationInfo file_2 263 20 263 33
  def loc_127 : location_info := LocationInfo file_2 263 20 263 21
  def loc_128 : location_info := LocationInfo file_2 263 20 263 21
  def loc_129 : location_info := LocationInfo file_2 263 24 263 33
  def loc_130 : location_info := LocationInfo file_2 263 24 263 33
  def loc_131 : location_info := LocationInfo file_2 263 24 263 25
  def loc_132 : location_info := LocationInfo file_2 263 24 263 25
  def loc_133 : location_info := LocationInfo file_2 263 17 263 18
  def loc_136 : location_info := LocationInfo file_2 255 2 255 10
  def loc_137 : location_info := LocationInfo file_2 255 2 255 10
  def loc_138 : location_info := LocationInfo file_2 255 11 255 14
  def loc_139 : location_info := LocationInfo file_2 255 12 255 14
  def loc_140 : location_info := LocationInfo file_2 255 16 255 23
  def loc_141 : location_info := LocationInfo file_2 255 16 255 23
  def loc_142 : location_info := LocationInfo file_2 253 19 253 32
  def loc_143 : location_info := LocationInfo file_2 253 19 253 28
  def loc_144 : location_info := LocationInfo file_2 253 19 253 28
  def loc_145 : location_info := LocationInfo file_2 253 19 253 20
  def loc_146 : location_info := LocationInfo file_2 253 19 253 20
  def loc_147 : location_info := LocationInfo file_2 253 31 253 32
  def loc_150 : location_info := LocationInfo file_2 250 68 250 70
  def loc_151 : location_info := LocationInfo file_2 250 76 250 89
  def loc_152 : location_info := LocationInfo file_2 250 78 250 87
  def loc_153 : location_info := LocationInfo file_2 250 86 250 87
  def loc_154 : location_info := LocationInfo file_2 250 84 250 85
  def loc_155 : location_info := LocationInfo file_2 250 5 250 66
  def loc_156 : location_info := LocationInfo file_2 250 5 250 14
  def loc_157 : location_info := LocationInfo file_2 250 5 250 14
  def loc_158 : location_info := LocationInfo file_2 250 5 250 6
  def loc_159 : location_info := LocationInfo file_2 250 5 250 6
  def loc_160 : location_info := LocationInfo file_2 250 17 250 66
  def loc_161 : location_info := LocationInfo file_2 250 17 250 61
  def loc_162 : location_info := LocationInfo file_2 250 17 250 39
  def loc_163 : location_info := LocationInfo file_2 250 17 250 35
  def loc_164 : location_info := LocationInfo file_2 250 38 250 39
  def loc_165 : location_info := LocationInfo file_2 250 42 250 61
  def loc_166 : location_info := LocationInfo file_2 250 64 250 66
  def loc_167 : location_info := LocationInfo file_2 246 47 248 3
  def loc_168 : location_info := LocationInfo file_2 247 4 247 11
  def loc_170 : location_info := LocationInfo file_2 246 2 248 3
  def loc_171 : location_info := LocationInfo file_2 246 5 246 45
  def loc_172 : location_info := LocationInfo file_2 246 5 246 33
  def loc_173 : location_info := LocationInfo file_2 246 5 246 22
  def loc_174 : location_info := LocationInfo file_2 246 5 246 22
  def loc_175 : location_info := LocationInfo file_2 246 23 246 32
  def loc_176 : location_info := LocationInfo file_2 246 23 246 32
  def loc_177 : location_info := LocationInfo file_2 246 23 246 24
  def loc_178 : location_info := LocationInfo file_2 246 23 246 24
  def loc_179 : location_info := LocationInfo file_2 246 37 246 45
  def loc_180 : location_info := LocationInfo file_2 246 37 246 45
  def loc_181 : location_info := LocationInfo file_2 246 37 246 38
  def loc_182 : location_info := LocationInfo file_2 246 37 246 38
  def loc_185 : location_info := LocationInfo file_2 96 2 96 11
  def loc_186 : location_info := LocationInfo file_2 97 2 97 53
  def loc_187 : location_info := LocationInfo file_2 98 2 98 18
  def loc_188 : location_info := LocationInfo file_2 99 2 99 21
  def loc_189 : location_info := LocationInfo file_2 100 2 100 17
  def loc_190 : location_info := LocationInfo file_2 108 2 111 3
  def loc_191 : location_info := LocationInfo file_2 108 6 108 11
  def loc_192 : location_info := LocationInfo file_2 108 2 111 3
  def loc_193 : location_info := LocationInfo file_2 108 30 111 3
  def loc_194 : location_info := LocationInfo file_2 109 4 109 37
  def loc_195 : location_info := LocationInfo file_2 110 4 110 37
  def loc_196 : location_info := LocationInfo file_2 108 2 111 3
  def loc_197 : location_info := LocationInfo file_2 108 22 108 28
  def loc_198 : location_info := LocationInfo file_2 108 22 108 23
  def loc_199 : location_info := LocationInfo file_2 108 22 108 28
  def loc_200 : location_info := LocationInfo file_2 108 22 108 28
  def loc_201 : location_info := LocationInfo file_2 108 22 108 23
  def loc_202 : location_info := LocationInfo file_2 108 27 108 28
  def loc_203 : location_info := LocationInfo file_2 110 4 110 32
  def loc_204 : location_info := LocationInfo file_2 110 4 110 26
  def loc_205 : location_info := LocationInfo file_2 110 4 110 20
  def loc_206 : location_info := LocationInfo file_2 110 4 110 18
  def loc_207 : location_info := LocationInfo file_2 110 4 110 18
  def loc_208 : location_info := LocationInfo file_2 110 4 110 15
  def loc_209 : location_info := LocationInfo file_2 110 4 110 15
  def loc_210 : location_info := LocationInfo file_2 110 6 110 14
  def loc_211 : location_info := LocationInfo file_2 110 6 110 14
  def loc_212 : location_info := LocationInfo file_2 110 6 110 7
  def loc_213 : location_info := LocationInfo file_2 110 6 110 7
  def loc_214 : location_info := LocationInfo file_2 110 16 110 17
  def loc_215 : location_info := LocationInfo file_2 110 16 110 17
  def loc_216 : location_info := LocationInfo file_2 110 35 110 36
  def loc_217 : location_info := LocationInfo file_2 109 4 109 22
  def loc_218 : location_info := LocationInfo file_2 109 4 109 18
  def loc_219 : location_info := LocationInfo file_2 109 4 109 18
  def loc_220 : location_info := LocationInfo file_2 109 4 109 15
  def loc_221 : location_info := LocationInfo file_2 109 4 109 15
  def loc_222 : location_info := LocationInfo file_2 109 6 109 14
  def loc_223 : location_info := LocationInfo file_2 109 6 109 14
  def loc_224 : location_info := LocationInfo file_2 109 6 109 7
  def loc_225 : location_info := LocationInfo file_2 109 6 109 7
  def loc_226 : location_info := LocationInfo file_2 109 16 109 17
  def loc_227 : location_info := LocationInfo file_2 109 16 109 17
  def loc_228 : location_info := LocationInfo file_2 109 25 109 36
  def loc_229 : location_info := LocationInfo file_2 109 34 109 35
  def loc_230 : location_info := LocationInfo file_2 108 13 108 20
  def loc_231 : location_info := LocationInfo file_2 108 13 108 14
  def loc_232 : location_info := LocationInfo file_2 108 13 108 14
  def loc_233 : location_info := LocationInfo file_2 108 17 108 20
  def loc_234 : location_info := LocationInfo file_2 108 17 108 20
  def loc_235 : location_info := LocationInfo file_2 108 6 108 7
  def loc_236 : location_info := LocationInfo file_2 108 10 108 11
  def loc_237 : location_info := LocationInfo file_2 100 2 100 10
  def loc_238 : location_info := LocationInfo file_2 100 2 100 3
  def loc_239 : location_info := LocationInfo file_2 100 2 100 3
  def loc_240 : location_info := LocationInfo file_2 100 13 100 16
  def loc_241 : location_info := LocationInfo file_2 100 13 100 16
  def loc_242 : location_info := LocationInfo file_2 99 2 99 10
  def loc_243 : location_info := LocationInfo file_2 99 2 99 3
  def loc_244 : location_info := LocationInfo file_2 99 2 99 3
  def loc_245 : location_info := LocationInfo file_2 99 13 99 20
  def loc_246 : location_info := LocationInfo file_2 99 13 99 20
  def loc_247 : location_info := LocationInfo file_2 98 2 98 11
  def loc_248 : location_info := LocationInfo file_2 98 2 98 3
  def loc_249 : location_info := LocationInfo file_2 98 2 98 3
  def loc_250 : location_info := LocationInfo file_2 98 14 98 17
  def loc_251 : location_info := LocationInfo file_2 98 14 98 17
  def loc_252 : location_info := LocationInfo file_2 97 18 97 52
  def loc_253 : location_info := LocationInfo file_2 97 18 97 25
  def loc_254 : location_info := LocationInfo file_2 97 18 97 25
  def loc_255 : location_info := LocationInfo file_2 97 26 97 51
  def loc_256 : location_info := LocationInfo file_2 97 26 97 45
  def loc_257 : location_info := LocationInfo file_2 97 48 97 51
  def loc_258 : location_info := LocationInfo file_2 97 48 97 51
  def loc_263 : location_info := LocationInfo file_2 122 4 122 21
  def loc_264 : location_info := LocationInfo file_2 122 11 122 20
  def loc_265 : location_info := LocationInfo file_2 122 11 122 14
  def loc_266 : location_info := LocationInfo file_2 122 11 122 14
  def loc_267 : location_info := LocationInfo file_2 122 17 122 20
  def loc_268 : location_info := LocationInfo file_2 122 17 122 20
  def loc_271 : location_info := LocationInfo file_2 137 4 137 55
  def loc_272 : location_info := LocationInfo file_2 143 4 152 5
  def loc_273 : location_info := LocationInfo file_2 143 13 152 5
  def loc_274 : location_info := LocationInfo file_2 144 8 146 9
  def loc_275 : location_info := LocationInfo file_2 147 8 149 9
  def loc_276 : location_info := LocationInfo file_2 150 8 150 22
  def loc_277 : location_info := LocationInfo file_2 150 22 150 33
  def loc_278 : location_info := LocationInfo file_2 151 8 151 46
  def loc_279 : location_info := LocationInfo file_2 151 8 151 16
  def loc_280 : location_info := LocationInfo file_2 151 19 151 45
  def loc_281 : location_info := LocationInfo file_2 151 19 151 33
  def loc_282 : location_info := LocationInfo file_2 151 20 151 28
  def loc_283 : location_info := LocationInfo file_2 151 20 151 28
  def loc_284 : location_info := LocationInfo file_2 151 31 151 32
  def loc_285 : location_info := LocationInfo file_2 151 36 151 45
  def loc_286 : location_info := LocationInfo file_2 151 36 151 45
  def loc_287 : location_info := LocationInfo file_2 151 36 151 37
  def loc_288 : location_info := LocationInfo file_2 151 36 151 37
  def loc_289 : location_info := LocationInfo file_2 150 8 150 21
  def loc_290 : location_info := LocationInfo file_2 150 8 150 17
  def loc_291 : location_info := LocationInfo file_2 150 8 150 17
  def loc_292 : location_info := LocationInfo file_2 150 8 150 9
  def loc_293 : location_info := LocationInfo file_2 150 8 150 9
  def loc_294 : location_info := LocationInfo file_2 150 20 150 21
  def loc_295 : location_info := LocationInfo file_2 147 97 149 9
  def loc_296 : location_info := LocationInfo file_2 148 12 148 28
  def loc_297 : location_info := LocationInfo file_2 148 19 148 27
  def loc_298 : location_info := LocationInfo file_2 148 19 148 27
  def loc_299 : location_info := LocationInfo file_2 147 8 149 9
  def loc_300 : location_info := LocationInfo file_2 147 11 147 95
  def loc_301 : location_info := LocationInfo file_2 147 11 147 51
  def loc_302 : location_info := LocationInfo file_2 147 11 147 36
  def loc_303 : location_info := LocationInfo file_2 147 11 147 36
  def loc_304 : location_info := LocationInfo file_2 147 11 147 32
  def loc_305 : location_info := LocationInfo file_2 147 11 147 32
  def loc_306 : location_info := LocationInfo file_2 147 11 147 22
  def loc_307 : location_info := LocationInfo file_2 147 11 147 22
  def loc_308 : location_info := LocationInfo file_2 147 13 147 21
  def loc_309 : location_info := LocationInfo file_2 147 13 147 21
  def loc_310 : location_info := LocationInfo file_2 147 13 147 14
  def loc_311 : location_info := LocationInfo file_2 147 13 147 14
  def loc_312 : location_info := LocationInfo file_2 147 23 147 31
  def loc_313 : location_info := LocationInfo file_2 147 23 147 31
  def loc_314 : location_info := LocationInfo file_2 147 40 147 51
  def loc_315 : location_info := LocationInfo file_2 147 49 147 50
  def loc_316 : location_info := LocationInfo file_2 147 55 147 95
  def loc_317 : location_info := LocationInfo file_2 147 55 147 88
  def loc_318 : location_info := LocationInfo file_2 147 55 147 88
  def loc_319 : location_info := LocationInfo file_2 147 55 147 84
  def loc_320 : location_info := LocationInfo file_2 147 55 147 78
  def loc_321 : location_info := LocationInfo file_2 147 55 147 76
  def loc_322 : location_info := LocationInfo file_2 147 55 147 76
  def loc_323 : location_info := LocationInfo file_2 147 55 147 66
  def loc_324 : location_info := LocationInfo file_2 147 55 147 66
  def loc_325 : location_info := LocationInfo file_2 147 57 147 65
  def loc_326 : location_info := LocationInfo file_2 147 57 147 65
  def loc_327 : location_info := LocationInfo file_2 147 57 147 58
  def loc_328 : location_info := LocationInfo file_2 147 57 147 58
  def loc_329 : location_info := LocationInfo file_2 147 67 147 75
  def loc_330 : location_info := LocationInfo file_2 147 67 147 75
  def loc_331 : location_info := LocationInfo file_2 147 92 147 95
  def loc_332 : location_info := LocationInfo file_2 147 92 147 95
  def loc_333 : location_info := LocationInfo file_2 144 147 146 9
  def loc_334 : location_info := LocationInfo file_2 145 12 145 28
  def loc_335 : location_info := LocationInfo file_2 145 19 145 27
  def loc_336 : location_info := LocationInfo file_2 145 19 145 27
  def loc_337 : location_info := LocationInfo file_2 144 8 146 9
  def loc_338 : location_info := LocationInfo file_2 144 11 144 145
  def loc_339 : location_info := LocationInfo file_2 144 11 144 51
  def loc_340 : location_info := LocationInfo file_2 144 11 144 36
  def loc_341 : location_info := LocationInfo file_2 144 11 144 36
  def loc_342 : location_info := LocationInfo file_2 144 11 144 32
  def loc_343 : location_info := LocationInfo file_2 144 11 144 32
  def loc_344 : location_info := LocationInfo file_2 144 11 144 22
  def loc_345 : location_info := LocationInfo file_2 144 11 144 22
  def loc_346 : location_info := LocationInfo file_2 144 13 144 21
  def loc_347 : location_info := LocationInfo file_2 144 13 144 21
  def loc_348 : location_info := LocationInfo file_2 144 13 144 14
  def loc_349 : location_info := LocationInfo file_2 144 13 144 14
  def loc_350 : location_info := LocationInfo file_2 144 23 144 31
  def loc_351 : location_info := LocationInfo file_2 144 23 144 31
  def loc_352 : location_info := LocationInfo file_2 144 40 144 51
  def loc_353 : location_info := LocationInfo file_2 144 49 144 50
  def loc_354 : location_info := LocationInfo file_2 144 55 144 145
  def loc_355 : location_info := LocationInfo file_2 144 56 144 96
  def loc_356 : location_info := LocationInfo file_2 144 56 144 81
  def loc_357 : location_info := LocationInfo file_2 144 56 144 81
  def loc_358 : location_info := LocationInfo file_2 144 56 144 77
  def loc_359 : location_info := LocationInfo file_2 144 56 144 77
  def loc_360 : location_info := LocationInfo file_2 144 56 144 67
  def loc_361 : location_info := LocationInfo file_2 144 56 144 67
  def loc_362 : location_info := LocationInfo file_2 144 58 144 66
  def loc_363 : location_info := LocationInfo file_2 144 58 144 66
  def loc_364 : location_info := LocationInfo file_2 144 58 144 59
  def loc_365 : location_info := LocationInfo file_2 144 58 144 59
  def loc_366 : location_info := LocationInfo file_2 144 68 144 76
  def loc_367 : location_info := LocationInfo file_2 144 68 144 76
  def loc_368 : location_info := LocationInfo file_2 144 85 144 96
  def loc_369 : location_info := LocationInfo file_2 144 94 144 95
  def loc_370 : location_info := LocationInfo file_2 144 100 144 144
  def loc_371 : location_info := LocationInfo file_2 144 100 144 137
  def loc_372 : location_info := LocationInfo file_2 144 100 144 137
  def loc_373 : location_info := LocationInfo file_2 144 100 144 133
  def loc_374 : location_info := LocationInfo file_2 144 100 144 123
  def loc_375 : location_info := LocationInfo file_2 144 100 144 121
  def loc_376 : location_info := LocationInfo file_2 144 100 144 121
  def loc_377 : location_info := LocationInfo file_2 144 100 144 111
  def loc_378 : location_info := LocationInfo file_2 144 100 144 111
  def loc_379 : location_info := LocationInfo file_2 144 102 144 110
  def loc_380 : location_info := LocationInfo file_2 144 102 144 110
  def loc_381 : location_info := LocationInfo file_2 144 102 144 103
  def loc_382 : location_info := LocationInfo file_2 144 102 144 103
  def loc_383 : location_info := LocationInfo file_2 144 112 144 120
  def loc_384 : location_info := LocationInfo file_2 144 112 144 120
  def loc_385 : location_info := LocationInfo file_2 144 141 144 144
  def loc_386 : location_info := LocationInfo file_2 144 141 144 144
  def loc_387 : location_info := LocationInfo file_2 143 10 143 11
  def loc_388 : location_info := LocationInfo file_2 137 22 137 54
  def loc_389 : location_info := LocationInfo file_2 137 22 137 38
  def loc_390 : location_info := LocationInfo file_2 137 22 137 38
  def loc_391 : location_info := LocationInfo file_2 137 39 137 48
  def loc_392 : location_info := LocationInfo file_2 137 39 137 48
  def loc_393 : location_info := LocationInfo file_2 137 39 137 40
  def loc_394 : location_info := LocationInfo file_2 137 39 137 40
  def loc_395 : location_info := LocationInfo file_2 137 50 137 53
  def loc_396 : location_info := LocationInfo file_2 137 50 137 53
  def loc_401 : location_info := LocationInfo file_2 165 4 165 32
  def loc_402 : location_info := LocationInfo file_2 166 4 166 40
  def loc_403 : location_info := LocationInfo file_2 167 4 167 36
  def loc_404 : location_info := LocationInfo file_2 168 4 168 47
  def loc_405 : location_info := LocationInfo file_2 169 4 173 5
  def loc_406 : location_info := LocationInfo file_2 175 4 175 28
  def loc_407 : location_info := LocationInfo file_2 176 4 176 28
  def loc_408 : location_info := LocationInfo file_2 177 4 177 32
  def loc_409 : location_info := LocationInfo file_2 179 4 179 20
  def loc_410 : location_info := LocationInfo file_2 179 11 179 19
  def loc_411 : location_info := LocationInfo file_2 179 11 179 19
  def loc_412 : location_info := LocationInfo file_2 177 4 177 23
  def loc_413 : location_info := LocationInfo file_2 177 4 177 17
  def loc_414 : location_info := LocationInfo file_2 177 4 177 11
  def loc_415 : location_info := LocationInfo file_2 177 4 177 8
  def loc_416 : location_info := LocationInfo file_2 177 4 177 8
  def loc_417 : location_info := LocationInfo file_2 177 26 177 31
  def loc_418 : location_info := LocationInfo file_2 177 26 177 31
  def loc_419 : location_info := LocationInfo file_2 176 4 176 21
  def loc_420 : location_info := LocationInfo file_2 176 4 176 17
  def loc_421 : location_info := LocationInfo file_2 176 4 176 11
  def loc_422 : location_info := LocationInfo file_2 176 4 176 8
  def loc_423 : location_info := LocationInfo file_2 176 4 176 8
  def loc_424 : location_info := LocationInfo file_2 176 24 176 27
  def loc_425 : location_info := LocationInfo file_2 176 24 176 27
  def loc_426 : location_info := LocationInfo file_2 175 4 175 13
  def loc_427 : location_info := LocationInfo file_2 175 4 175 8
  def loc_428 : location_info := LocationInfo file_2 175 4 175 8
  def loc_429 : location_info := LocationInfo file_2 175 16 175 27
  def loc_430 : location_info := LocationInfo file_2 175 25 175 26
  def loc_431 : location_info := LocationInfo file_2 169 34 171 5
  def loc_432 : location_info := LocationInfo file_2 170 8 170 39
  def loc_433 : location_info := LocationInfo file_2 170 8 170 16
  def loc_434 : location_info := LocationInfo file_2 170 19 170 38
  def loc_435 : location_info := LocationInfo file_2 170 19 170 38
  def loc_436 : location_info := LocationInfo file_2 170 19 170 32
  def loc_437 : location_info := LocationInfo file_2 170 19 170 26
  def loc_438 : location_info := LocationInfo file_2 170 19 170 23
  def loc_439 : location_info := LocationInfo file_2 170 19 170 23
  def loc_440 : location_info := LocationInfo file_2 171 11 173 5
  def loc_441 : location_info := LocationInfo file_2 171 40 173 5
  def loc_442 : location_info := LocationInfo file_2 172 6 172 20
  def loc_443 : location_info := LocationInfo file_2 172 6 172 14
  def loc_444 : location_info := LocationInfo file_2 172 6 172 7
  def loc_445 : location_info := LocationInfo file_2 172 6 172 7
  def loc_446 : location_info := LocationInfo file_2 172 6 172 20
  def loc_447 : location_info := LocationInfo file_2 172 6 172 20
  def loc_448 : location_info := LocationInfo file_2 172 6 172 14
  def loc_449 : location_info := LocationInfo file_2 172 6 172 7
  def loc_450 : location_info := LocationInfo file_2 172 6 172 7
  def loc_451 : location_info := LocationInfo file_2 172 18 172 19
  def loc_452 : location_info := LocationInfo file_2 171 11 173 5
  def loc_453 : location_info := LocationInfo file_2 171 14 171 38
  def loc_454 : location_info := LocationInfo file_2 171 14 171 23
  def loc_455 : location_info := LocationInfo file_2 171 14 171 23
  def loc_456 : location_info := LocationInfo file_2 171 14 171 18
  def loc_457 : location_info := LocationInfo file_2 171 14 171 18
  def loc_458 : location_info := LocationInfo file_2 171 27 171 38
  def loc_459 : location_info := LocationInfo file_2 171 36 171 37
  def loc_460 : location_info := LocationInfo file_2 169 8 169 32
  def loc_461 : location_info := LocationInfo file_2 169 8 169 17
  def loc_462 : location_info := LocationInfo file_2 169 8 169 17
  def loc_463 : location_info := LocationInfo file_2 169 8 169 12
  def loc_464 : location_info := LocationInfo file_2 169 8 169 12
  def loc_465 : location_info := LocationInfo file_2 169 21 169 32
  def loc_466 : location_info := LocationInfo file_2 169 30 169 31
  def loc_467 : location_info := LocationInfo file_2 168 24 168 46
  def loc_468 : location_info := LocationInfo file_2 168 25 168 46
  def loc_469 : location_info := LocationInfo file_2 168 25 168 46
  def loc_470 : location_info := LocationInfo file_2 168 25 168 36
  def loc_471 : location_info := LocationInfo file_2 168 25 168 36
  def loc_472 : location_info := LocationInfo file_2 168 27 168 35
  def loc_473 : location_info := LocationInfo file_2 168 27 168 35
  def loc_474 : location_info := LocationInfo file_2 168 27 168 28
  def loc_475 : location_info := LocationInfo file_2 168 27 168 28
  def loc_476 : location_info := LocationInfo file_2 168 37 168 45
  def loc_477 : location_info := LocationInfo file_2 168 37 168 45
  def loc_480 : location_info := LocationInfo file_2 167 21 167 35
  def loc_483 : location_info := LocationInfo file_2 166 22 166 39
  def loc_484 : location_info := LocationInfo file_2 166 22 166 31
  def loc_485 : location_info := LocationInfo file_2 166 22 166 31
  def loc_486 : location_info := LocationInfo file_2 166 32 166 33
  def loc_487 : location_info := LocationInfo file_2 166 32 166 33
  def loc_488 : location_info := LocationInfo file_2 166 35 166 38
  def loc_489 : location_info := LocationInfo file_2 166 35 166 38
  def loc_492 : location_info := LocationInfo file_2 165 4 165 28
  def loc_493 : location_info := LocationInfo file_2 165 4 165 28
  def loc_494 : location_info := LocationInfo file_2 165 29 165 30
  def loc_495 : location_info := LocationInfo file_2 165 29 165 30
  def loc_498 : location_info := LocationInfo file_2 190 4 190 40
  def loc_499 : location_info := LocationInfo file_2 191 4 191 47
  def loc_500 : location_info := LocationInfo file_2 193 4 197 5
  def loc_501 : location_info := LocationInfo file_2 193 34 195 5
  def loc_502 : location_info := LocationInfo file_2 194 8 194 37
  def loc_503 : location_info := LocationInfo file_2 194 15 194 36
  def loc_504 : location_info := LocationInfo file_2 194 16 194 36
  def loc_505 : location_info := LocationInfo file_2 194 17 194 36
  def loc_506 : location_info := LocationInfo file_2 194 17 194 36
  def loc_507 : location_info := LocationInfo file_2 194 17 194 30
  def loc_508 : location_info := LocationInfo file_2 194 17 194 24
  def loc_509 : location_info := LocationInfo file_2 194 17 194 21
  def loc_510 : location_info := LocationInfo file_2 194 17 194 21
  def loc_511 : location_info := LocationInfo file_2 195 11 197 5
  def loc_512 : location_info := LocationInfo file_2 196 8 196 30
  def loc_513 : location_info := LocationInfo file_2 196 15 196 29
  def loc_514 : location_info := LocationInfo file_2 193 8 193 32
  def loc_515 : location_info := LocationInfo file_2 193 8 193 17
  def loc_516 : location_info := LocationInfo file_2 193 8 193 17
  def loc_517 : location_info := LocationInfo file_2 193 8 193 12
  def loc_518 : location_info := LocationInfo file_2 193 8 193 12
  def loc_519 : location_info := LocationInfo file_2 193 21 193 32
  def loc_520 : location_info := LocationInfo file_2 193 30 193 31
  def loc_521 : location_info := LocationInfo file_2 191 24 191 46
  def loc_522 : location_info := LocationInfo file_2 191 25 191 46
  def loc_523 : location_info := LocationInfo file_2 191 25 191 46
  def loc_524 : location_info := LocationInfo file_2 191 25 191 36
  def loc_525 : location_info := LocationInfo file_2 191 25 191 36
  def loc_526 : location_info := LocationInfo file_2 191 27 191 35
  def loc_527 : location_info := LocationInfo file_2 191 27 191 35
  def loc_528 : location_info := LocationInfo file_2 191 27 191 28
  def loc_529 : location_info := LocationInfo file_2 191 27 191 28
  def loc_530 : location_info := LocationInfo file_2 191 37 191 45
  def loc_531 : location_info := LocationInfo file_2 191 37 191 45
  def loc_534 : location_info := LocationInfo file_2 190 22 190 39
  def loc_535 : location_info := LocationInfo file_2 190 22 190 31
  def loc_536 : location_info := LocationInfo file_2 190 22 190 31
  def loc_537 : location_info := LocationInfo file_2 190 32 190 33
  def loc_538 : location_info := LocationInfo file_2 190 32 190 33
  def loc_539 : location_info := LocationInfo file_2 190 35 190 38
  def loc_540 : location_info := LocationInfo file_2 190 35 190 38
  def loc_545 : location_info := LocationInfo file_2 209 4 209 18
  def loc_546 : location_info := LocationInfo file_2 210 4 210 40
  def loc_547 : location_info := LocationInfo file_2 211 4 211 47
  def loc_548 : location_info := LocationInfo file_2 213 4 220 5
  def loc_549 : location_info := LocationInfo file_2 213 34 218 5
  def loc_550 : location_info := LocationInfo file_2 214 8 214 38
  def loc_551 : location_info := LocationInfo file_2 215 8 215 32
  def loc_552 : location_info := LocationInfo file_2 216 8 216 36
  def loc_553 : location_info := LocationInfo file_2 217 8 217 23
  def loc_554 : location_info := LocationInfo file_2 217 15 217 22
  def loc_555 : location_info := LocationInfo file_2 217 15 217 22
  def loc_556 : location_info := LocationInfo file_2 216 8 216 29
  def loc_557 : location_info := LocationInfo file_2 216 8 216 25
  def loc_558 : location_info := LocationInfo file_2 216 8 216 15
  def loc_559 : location_info := LocationInfo file_2 216 8 216 12
  def loc_560 : location_info := LocationInfo file_2 216 8 216 12
  def loc_561 : location_info := LocationInfo file_2 216 32 216 35
  def loc_562 : location_info := LocationInfo file_2 216 32 216 35
  def loc_563 : location_info := LocationInfo file_2 215 8 215 17
  def loc_564 : location_info := LocationInfo file_2 215 8 215 12
  def loc_565 : location_info := LocationInfo file_2 215 8 215 12
  def loc_566 : location_info := LocationInfo file_2 215 20 215 31
  def loc_567 : location_info := LocationInfo file_2 215 29 215 30
  def loc_568 : location_info := LocationInfo file_2 214 8 214 15
  def loc_569 : location_info := LocationInfo file_2 214 18 214 37
  def loc_570 : location_info := LocationInfo file_2 214 18 214 37
  def loc_571 : location_info := LocationInfo file_2 214 18 214 31
  def loc_572 : location_info := LocationInfo file_2 214 18 214 25
  def loc_573 : location_info := LocationInfo file_2 214 18 214 22
  def loc_574 : location_info := LocationInfo file_2 214 18 214 22
  def loc_575 : location_info := LocationInfo file_2 218 11 220 5
  def loc_576 : location_info := LocationInfo file_2 219 8 219 30
  def loc_577 : location_info := LocationInfo file_2 219 15 219 29
  def loc_578 : location_info := LocationInfo file_2 213 8 213 32
  def loc_579 : location_info := LocationInfo file_2 213 8 213 17
  def loc_580 : location_info := LocationInfo file_2 213 8 213 17
  def loc_581 : location_info := LocationInfo file_2 213 8 213 12
  def loc_582 : location_info := LocationInfo file_2 213 8 213 12
  def loc_583 : location_info := LocationInfo file_2 213 21 213 32
  def loc_584 : location_info := LocationInfo file_2 213 30 213 31
  def loc_585 : location_info := LocationInfo file_2 211 24 211 46
  def loc_586 : location_info := LocationInfo file_2 211 25 211 46
  def loc_587 : location_info := LocationInfo file_2 211 25 211 46
  def loc_588 : location_info := LocationInfo file_2 211 25 211 36
  def loc_589 : location_info := LocationInfo file_2 211 25 211 36
  def loc_590 : location_info := LocationInfo file_2 211 27 211 35
  def loc_591 : location_info := LocationInfo file_2 211 27 211 35
  def loc_592 : location_info := LocationInfo file_2 211 27 211 28
  def loc_593 : location_info := LocationInfo file_2 211 27 211 28
  def loc_594 : location_info := LocationInfo file_2 211 37 211 45
  def loc_595 : location_info := LocationInfo file_2 211 37 211 45
  def loc_598 : location_info := LocationInfo file_2 210 22 210 39
  def loc_599 : location_info := LocationInfo file_2 210 22 210 31
  def loc_600 : location_info := LocationInfo file_2 210 22 210 31
  def loc_601 : location_info := LocationInfo file_2 210 32 210 33
  def loc_602 : location_info := LocationInfo file_2 210 32 210 33
  def loc_603 : location_info := LocationInfo file_2 210 35 210 38
  def loc_604 : location_info := LocationInfo file_2 210 35 210 38
  def loc_609 : location_info := LocationInfo file_2 230 2 230 11
  def loc_610 : location_info := LocationInfo file_2 230 9 230 10

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [empty]. -/
  def struct_empty : struct_layout := {
    sl_members := [
      (some "dummy", it_layout size_t)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [entry]. -/
  def struct_entry : struct_layout := {
    sl_members := [
      (some "key", it_layout size_t),
      (some "value", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [tombstone]. -/
  def struct_tombstone : struct_layout := {
    sl_members := [
      (some "key", it_layout size_t)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [fixed_size_map]. -/
  def struct_fixed_size_map : struct_layout := {
    sl_members := [
      (some "items", void*),
      (some "count", it_layout size_t),
      (some "length", it_layout size_t)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of union [item_union]. -/
  def union_item_union : union_layout := {
    ul_members := [
      ("empty", layout_of struct_empty),
      ("entry", layout_of struct_entry),
      ("tombstone", layout_of struct_tombstone)
    ],
    ul_nodup := by decide, ul_size := by decide
  }

  /- Definition of struct [item]. -/
  def struct_item : struct_layout := {
    sl_members := [
      (some "tag", it_layout size_t),
      (some "u", ul_layout union_item_union)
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
          LocInfoE loc_32 (Call (LocInfoE loc_34 (global_malloc)) [ LocInfoE loc_35 (use{IntOp size_t} (LocInfoE loc_36 ("sz"))) ]) ;
        locinfo: loc_28 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_28 ((LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_31 (NULL)))
        then
        locinfo: loc_24 ;
          Goto "#2"
        else
        locinfo: loc_20 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_20 ;
        Return (LocInfoE loc_21 (use{PtrOp} (LocInfoE loc_22 ("p"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_24 ;
        expr: (LocInfoE loc_24 (Call (LocInfoE loc_26 (global_safe_exit)) [  ])) ;
        locinfo: loc_20 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_20 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [fsm_realloc_if_necessary]. -/
  def impl_fsm_realloc_if_necessary (global_compute_min_count global_free global_fsm_init global_fsm_insert : loc): function := {
    f_args := [
      ("m", void*)
    ],
    f_local_vars := [
      ("i", it_layout size_t),
      ("m2", layout_of struct_fixed_size_map),
      ("new_len", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_171 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_171 ((LocInfoE loc_172 (Call (LocInfoE loc_174 (global_compute_min_count)) [ LocInfoE loc_175 (use{IntOp size_t} (LocInfoE loc_176 ((LocInfoE loc_177 (!{PtrOp} (LocInfoE loc_178 ("m")))) at{struct_fixed_size_map} "length"))) ])) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_179 (use{IntOp size_t} (LocInfoE loc_180 ((LocInfoE loc_181 (!{PtrOp} (LocInfoE loc_182 ("m")))) at{struct_fixed_size_map} "count")))))
        then
        locinfo: loc_168 ;
          Goto "#14"
        else
        locinfo: loc_155 ;
          Goto "#15"
      ]> (
      <[ "#1" :=
        locinfo: loc_155 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_155 ((LocInfoE loc_156 (use{IntOp size_t} (LocInfoE loc_157 ((LocInfoE loc_158 (!{PtrOp} (LocInfoE loc_159 ("m")))) at{struct_fixed_size_map} "length")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_160 ((LocInfoE loc_161 ((LocInfoE loc_162 ((LocInfoE loc_163 (i2v (max_int size_t) size_t)) /{IntOp size_t, IntOp size_t} (LocInfoE loc_164 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_164 (i2v 2 i32)))))) /{IntOp size_t, IntOp size_t} (LocInfoE loc_165 (i2v (layout_of struct_item).ly_size size_t)))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_166 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_166 (i2v 16 i32)))))))
        then
        Goto "#9"
        else
        locinfo: loc_152 ;
          Goto "#10"
      ]> (
      <[ "#10" :=
        locinfo: loc_152 ;
        Goto "#11"
      ]> (
      <[ "#11" :=
        locinfo: loc_154 ;
        if{IntOp i32, none}: LocInfoE loc_154 (i2v 1 i32)
        then
        locinfo: loc_152 ;
          Goto "#12"
        else
        Goto "#13"
      ]> (
      <[ "#12" :=
        locinfo: loc_152 ;
        Goto "#11"
      ]> (
      <[ "#13" :=
        Goto "#2"
      ]> (
      <[ "#14" :=
        locinfo: loc_168 ;
        Return (VOID)
      ]> (
      <[ "#15" :=
        locinfo: loc_155 ;
        Goto "#1"
      ]> (
      <[ "#2" :=
        "new_len" <-{ IntOp size_t }
          LocInfoE loc_142 ((LocInfoE loc_143 (use{IntOp size_t} (LocInfoE loc_144 ((LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("m")))) at{struct_fixed_size_map} "length")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_147 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_147 (i2v 2 i32))))) ;
        locinfo: loc_45 ;
        expr: (LocInfoE loc_45 (Call (LocInfoE loc_137 (global_fsm_init)) [ LocInfoE loc_138 (&(LocInfoE loc_139 ("m2"))) ,
        LocInfoE loc_140 (use{IntOp size_t} (LocInfoE loc_141 ("new_len"))) ])) ;
        "i" <-{ IntOp size_t }
          LocInfoE loc_133 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_133 (i2v 0 i32))) ;
        locinfo: loc_48 ;
        Goto "#3"
      ]> (
      <[ "#3" :=
        locinfo: loc_126 ;
        if{IntOp i32, none}: LocInfoE loc_126 ((LocInfoE loc_127 (use{IntOp size_t} (LocInfoE loc_128 ("i")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_129 (use{IntOp size_t} (LocInfoE loc_130 ((LocInfoE loc_131 (!{PtrOp} (LocInfoE loc_132 ("m")))) at{struct_fixed_size_map} "length")))))
        then
        locinfo: loc_111 ;
          Goto "#4"
        else
        locinfo: loc_49 ;
          Goto "#5"
      ]> (
      <[ "#4" :=
        locinfo: loc_111 ;
        if{IntOp i32, some "#6"}: LocInfoE loc_111 ((LocInfoE loc_112 (use{IntOp size_t} (LocInfoE loc_113 ((LocInfoE loc_115 ((LocInfoE loc_118 (!{PtrOp} (LocInfoE loc_119 ((LocInfoE loc_120 (!{PtrOp} (LocInfoE loc_121 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_122 (use{IntOp size_t} (LocInfoE loc_123 ("i")))))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_124 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_125 (i2v 1 i32)))))
        then
        locinfo: loc_77 ;
          Goto "#7"
        else
        locinfo: loc_64 ;
          Goto "#8"
      ]> (
      <[ "#5" :=
        locinfo: loc_49 ;
        expr: (LocInfoE loc_49 (Call (LocInfoE loc_57 (global_free)) [ LocInfoE loc_58 (use{PtrOp} (LocInfoE loc_59 ((LocInfoE loc_60 (!{PtrOp} (LocInfoE loc_61 ("m")))) at{struct_fixed_size_map} "items"))) ])) ;
        locinfo: loc_50 ;
        LocInfoE loc_52 (!{PtrOp} (LocInfoE loc_53 ("m"))) <-{ StructOp struct_fixed_size_map ([ PtrOp , IntOp size_t , IntOp size_t ]) }
          LocInfoE loc_54 (use{StructOp struct_fixed_size_map ([ PtrOp , IntOp size_t , IntOp size_t ])} (LocInfoE loc_55 ("m2"))) ;
        Return (VOID)
      ]> (
      <[ "#6" :=
        locinfo: loc_64 ;
        expr: (LocInfoE loc_73 (&(LocInfoE loc_74 ((LocInfoE loc_75 ("m2")) at{struct_fixed_size_map} "length")))) ;
        locinfo: loc_66 ;
        Goto "__cerb_continue4"
      ]> (
      <[ "#7" :=
        locinfo: loc_77 ;
        expr: (LocInfoE loc_77 (Call (LocInfoE loc_79 (global_fsm_insert)) [ LocInfoE loc_80 (&(LocInfoE loc_81 ("m2"))) ,
        LocInfoE loc_82 (use{IntOp size_t} (LocInfoE loc_83 ((LocInfoE loc_84 ((LocInfoE loc_85 ((LocInfoE loc_87 ((LocInfoE loc_90 (!{PtrOp} (LocInfoE loc_91 ((LocInfoE loc_92 (!{PtrOp} (LocInfoE loc_93 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_94 (use{IntOp size_t} (LocInfoE loc_95 ("i")))))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "key"))) ,
        LocInfoE loc_96 (use{PtrOp} (LocInfoE loc_97 ((LocInfoE loc_98 ((LocInfoE loc_99 ((LocInfoE loc_101 ((LocInfoE loc_104 (!{PtrOp} (LocInfoE loc_105 ((LocInfoE loc_106 (!{PtrOp} (LocInfoE loc_107 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_108 (use{IntOp size_t} (LocInfoE loc_109 ("i")))))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "value"))) ])) ;
        locinfo: loc_64 ;
        Goto "#6"
      ]> (
      <[ "#8" :=
        locinfo: loc_64 ;
        Goto "#6"
      ]> (
      <[ "#9" :=
        Goto "#2"
      ]> (
      <[ "__cerb_continue4" :=
        LocInfoE loc_68 ("i") <-{ IntOp size_t }
          (use{IntOp size_t} (LocInfoE loc_71 ("i"))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_72 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_72 (i2v 1 i32)))) ;
        locinfo: loc_48 ;
        Goto "#3"
      ]> ∅))))))))))))))))
    )
  }

  /- Definition of function [fsm_init]. -/
  def impl_fsm_init (global_xmalloc : loc): function := {
    f_args := [
      ("m", void*),
      ("len", it_layout size_t)
    ],
    f_local_vars := [
      ("i", it_layout size_t),
      ("storage", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "storage" <-{ PtrOp }
          LocInfoE loc_252 (Call (LocInfoE loc_254 (global_xmalloc)) [ LocInfoE loc_255 ((LocInfoE loc_256 (i2v (layout_of struct_item).ly_size size_t)) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_257 (use{IntOp size_t} (LocInfoE loc_258 ("len"))))) ]) ;
        locinfo: loc_187 ;
        LocInfoE loc_247 ((LocInfoE loc_248 (!{PtrOp} (LocInfoE loc_249 ("m")))) at{struct_fixed_size_map} "length") <-{ IntOp size_t }
          LocInfoE loc_250 (use{IntOp size_t} (LocInfoE loc_251 ("len"))) ;
        locinfo: loc_188 ;
        LocInfoE loc_242 ((LocInfoE loc_243 (!{PtrOp} (LocInfoE loc_244 ("m")))) at{struct_fixed_size_map} "items") <-{ PtrOp }
          LocInfoE loc_245 (use{PtrOp} (LocInfoE loc_246 ("storage"))) ;
        locinfo: loc_189 ;
        LocInfoE loc_237 ((LocInfoE loc_238 (!{PtrOp} (LocInfoE loc_239 ("m")))) at{struct_fixed_size_map} "count") <-{ IntOp size_t }
          LocInfoE loc_240 (use{IntOp size_t} (LocInfoE loc_241 ("len"))) ;
        locinfo: loc_191 ;
        LocInfoE loc_235 ("i") <-{ IntOp size_t }
          LocInfoE loc_236 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_236 (i2v 0 i32))) ;
        locinfo: loc_192 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_230 ;
        if{IntOp i32, none}: LocInfoE loc_230 ((LocInfoE loc_231 (use{IntOp size_t} (LocInfoE loc_232 ("i")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_233 (use{IntOp size_t} (LocInfoE loc_234 ("len")))))
        then
        locinfo: loc_194 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_194 ;
        LocInfoE loc_217 ((LocInfoE loc_219 ((LocInfoE loc_222 (!{PtrOp} (LocInfoE loc_223 ((LocInfoE loc_224 (!{PtrOp} (LocInfoE loc_225 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_226 (use{IntOp size_t} (LocInfoE loc_227 ("i")))))) at{struct_item} "tag") <-{ IntOp size_t }
          LocInfoE loc_228 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_229 (i2v 0 i32))) ;
        locinfo: loc_195 ;
        LocInfoE loc_203 ((LocInfoE loc_204 ((LocInfoE loc_205 ((LocInfoE loc_207 ((LocInfoE loc_210 (!{PtrOp} (LocInfoE loc_211 ((LocInfoE loc_212 (!{PtrOp} (LocInfoE loc_213 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_214 (use{IntOp size_t} (LocInfoE loc_215 ("i")))))) at{struct_item} "u")) at_union{union_item_union} "empty")) at{struct_empty} "dummy") <-{ IntOp size_t }
          LocInfoE loc_216 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_216 (i2v 0 i32))) ;
        locinfo: loc_196 ;
        Goto "__cerb_continue1"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> (
      <[ "__cerb_continue1" :=
        locinfo: loc_197 ;
        LocInfoE loc_198 ("i") <-{ IntOp size_t }
          LocInfoE loc_199 ((LocInfoE loc_200 (use{IntOp size_t} (LocInfoE loc_201 ("i")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_202 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_202 (i2v 1 i32))))) ;
        locinfo: loc_192 ;
        Goto "#1"
      ]> ∅))))
    )
  }

  /- Definition of function [fsm_slot_for_key]. -/
  def impl_fsm_slot_for_key : function := {
    f_args := [
      ("len", it_layout size_t),
      ("key", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_263 ;
        Return (LocInfoE loc_264 ((LocInfoE loc_265 (use{IntOp size_t} (LocInfoE loc_266 ("key")))) %{IntOp size_t, IntOp size_t} (LocInfoE loc_267 (use{IntOp size_t} (LocInfoE loc_268 ("len"))))))
      ]> ∅
    )
  }

  /- Definition of function [fsm_probe]. -/
  def impl_fsm_probe (global_fsm_slot_for_key : loc): function := {
    f_args := [
      ("m", void*),
      ("key", it_layout size_t)
    ],
    f_local_vars := [
      ("slot_idx", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "slot_idx" <-{ IntOp size_t }
          LocInfoE loc_388 (Call (LocInfoE loc_390 (global_fsm_slot_for_key)) [ LocInfoE loc_391 (use{IntOp size_t} (LocInfoE loc_392 ((LocInfoE loc_393 (!{PtrOp} (LocInfoE loc_394 ("m")))) at{struct_fixed_size_map} "length"))) ,
          LocInfoE loc_395 (use{IntOp size_t} (LocInfoE loc_396 ("key"))) ]) ;
        locinfo: loc_272 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_387 ;
        if{IntOp i32, none}: LocInfoE loc_387 (i2v 1 i32)
        then
        locinfo: loc_338 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_338 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_338 ((LocInfoE loc_339 ((LocInfoE loc_340 (use{IntOp size_t} (LocInfoE loc_341 ((LocInfoE loc_343 ((LocInfoE loc_346 (!{PtrOp} (LocInfoE loc_347 ((LocInfoE loc_348 (!{PtrOp} (LocInfoE loc_349 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_350 (use{IntOp size_t} (LocInfoE loc_351 ("slot_idx")))))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_352 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_353 (i2v 0 i32)))))) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_354 ((LocInfoE loc_355 ((LocInfoE loc_356 (use{IntOp size_t} (LocInfoE loc_357 ((LocInfoE loc_359 ((LocInfoE loc_362 (!{PtrOp} (LocInfoE loc_363 ((LocInfoE loc_364 (!{PtrOp} (LocInfoE loc_365 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_366 (use{IntOp size_t} (LocInfoE loc_367 ("slot_idx")))))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_368 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_369 (i2v 2 i32)))))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_370 ((LocInfoE loc_371 (use{IntOp size_t} (LocInfoE loc_372 ((LocInfoE loc_373 ((LocInfoE loc_374 ((LocInfoE loc_376 ((LocInfoE loc_379 (!{PtrOp} (LocInfoE loc_380 ((LocInfoE loc_381 (!{PtrOp} (LocInfoE loc_382 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_383 (use{IntOp size_t} (LocInfoE loc_384 ("slot_idx")))))) at{struct_item} "u")) at_union{union_item_union} "tombstone")) at{struct_tombstone} "key")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_385 (use{IntOp size_t} (LocInfoE loc_386 ("key")))))))))
        then
        locinfo: loc_334 ;
          Goto "#8"
        else
        locinfo: loc_300 ;
          Goto "#9"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_300 ;
        if{IntOp i32, some "#5"}: LocInfoE loc_300 ((LocInfoE loc_301 ((LocInfoE loc_302 (use{IntOp size_t} (LocInfoE loc_303 ((LocInfoE loc_305 ((LocInfoE loc_308 (!{PtrOp} (LocInfoE loc_309 ((LocInfoE loc_310 (!{PtrOp} (LocInfoE loc_311 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_312 (use{IntOp size_t} (LocInfoE loc_313 ("slot_idx")))))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_314 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_315 (i2v 1 i32)))))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_316 ((LocInfoE loc_317 (use{IntOp size_t} (LocInfoE loc_318 ((LocInfoE loc_319 ((LocInfoE loc_320 ((LocInfoE loc_322 ((LocInfoE loc_325 (!{PtrOp} (LocInfoE loc_326 ((LocInfoE loc_327 (!{PtrOp} (LocInfoE loc_328 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_329 (use{IntOp size_t} (LocInfoE loc_330 ("slot_idx")))))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "key")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_331 (use{IntOp size_t} (LocInfoE loc_332 ("key")))))))
        then
        locinfo: loc_296 ;
          Goto "#6"
        else
        locinfo: loc_276 ;
          Goto "#7"
      ]> (
      <[ "#5" :=
        locinfo: loc_276 ;
        expr: (LocInfoE loc_289 ((LocInfoE loc_290 (use{IntOp size_t} (LocInfoE loc_291 ((LocInfoE loc_292 (!{PtrOp} (LocInfoE loc_293 ("m")))) at{struct_fixed_size_map} "length")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_294 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_294 (i2v 0 i32)))))) ;
        locinfo: loc_278 ;
        LocInfoE loc_279 ("slot_idx") <-{ IntOp size_t }
          LocInfoE loc_280 ((LocInfoE loc_281 ((LocInfoE loc_282 (use{IntOp size_t} (LocInfoE loc_283 ("slot_idx")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_284 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_284 (i2v 1 i32)))))) %{IntOp size_t, IntOp size_t} (LocInfoE loc_285 (use{IntOp size_t} (LocInfoE loc_286 ((LocInfoE loc_287 (!{PtrOp} (LocInfoE loc_288 ("m")))) at{struct_fixed_size_map} "length"))))) ;
        locinfo: loc_272 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_296 ;
        Return (LocInfoE loc_297 (use{IntOp size_t} (LocInfoE loc_298 ("slot_idx"))))
      ]> (
      <[ "#7" :=
        locinfo: loc_276 ;
        Goto "#5"
      ]> (
      <[ "#8" :=
        locinfo: loc_334 ;
        Return (LocInfoE loc_335 (use{IntOp size_t} (LocInfoE loc_336 ("slot_idx"))))
      ]> (
      <[ "#9" :=
        locinfo: loc_300 ;
        Goto "#4"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [fsm_insert]. -/
  def impl_fsm_insert (global_fsm_probe global_fsm_realloc_if_necessary : loc): function := {
    f_args := [
      ("m", void*),
      ("key", it_layout size_t),
      ("value", void*)
    ],
    f_local_vars := [
      ("item", void*),
      ("replaced", void*),
      ("slot_idx", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_401 ;
        expr: (LocInfoE loc_401 (Call (LocInfoE loc_493 (global_fsm_realloc_if_necessary)) [ LocInfoE loc_494 (use{PtrOp} (LocInfoE loc_495 ("m"))) ])) ;
        "slot_idx" <-{ IntOp size_t }
          LocInfoE loc_483 (Call (LocInfoE loc_485 (global_fsm_probe)) [ LocInfoE loc_486 (use{PtrOp} (LocInfoE loc_487 ("m"))) ,
          LocInfoE loc_488 (use{IntOp size_t} (LocInfoE loc_489 ("key"))) ]) ;
        "replaced" <-{ PtrOp } LocInfoE loc_480 (NULL) ;
        "item" <-{ PtrOp }
          LocInfoE loc_467 (&(LocInfoE loc_469 ((LocInfoE loc_472 (!{PtrOp} (LocInfoE loc_473 ((LocInfoE loc_474 (!{PtrOp} (LocInfoE loc_475 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_476 (use{IntOp size_t} (LocInfoE loc_477 ("slot_idx"))))))) ;
        locinfo: loc_460 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_460 ((LocInfoE loc_461 (use{IntOp size_t} (LocInfoE loc_462 ((LocInfoE loc_463 (!{PtrOp} (LocInfoE loc_464 ("item")))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_465 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_466 (i2v 1 i32)))))
        then
        locinfo: loc_432 ;
          Goto "#2"
        else
        locinfo: loc_453 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_406 ;
        LocInfoE loc_426 ((LocInfoE loc_427 (!{PtrOp} (LocInfoE loc_428 ("item")))) at{struct_item} "tag") <-{ IntOp size_t }
          LocInfoE loc_429 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_430 (i2v 1 i32))) ;
        locinfo: loc_407 ;
        LocInfoE loc_419 ((LocInfoE loc_420 ((LocInfoE loc_421 ((LocInfoE loc_422 (!{PtrOp} (LocInfoE loc_423 ("item")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "key") <-{ IntOp size_t }
          LocInfoE loc_424 (use{IntOp size_t} (LocInfoE loc_425 ("key"))) ;
        locinfo: loc_408 ;
        LocInfoE loc_412 ((LocInfoE loc_413 ((LocInfoE loc_414 ((LocInfoE loc_415 (!{PtrOp} (LocInfoE loc_416 ("item")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "value") <-{ PtrOp }
          LocInfoE loc_417 (use{PtrOp} (LocInfoE loc_418 ("value"))) ;
        locinfo: loc_409 ;
        Return (LocInfoE loc_410 (use{PtrOp} (LocInfoE loc_411 ("replaced"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_432 ;
        LocInfoE loc_433 ("replaced") <-{ PtrOp }
          LocInfoE loc_434 (use{PtrOp} (LocInfoE loc_435 ((LocInfoE loc_436 ((LocInfoE loc_437 ((LocInfoE loc_438 (!{PtrOp} (LocInfoE loc_439 ("item")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "value"))) ;
        locinfo: loc_406 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_453 ;
        if{IntOp i32, none}: LocInfoE loc_453 ((LocInfoE loc_454 (use{IntOp size_t} (LocInfoE loc_455 ((LocInfoE loc_456 (!{PtrOp} (LocInfoE loc_457 ("item")))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_458 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_459 (i2v 0 i32)))))
        then
        locinfo: loc_442 ;
          Goto "#4"
        else
        locinfo: loc_406 ;
          Goto "#5"
      ]> (
      <[ "#4" :=
        locinfo: loc_442 ;
        LocInfoE loc_443 ((LocInfoE loc_444 (!{PtrOp} (LocInfoE loc_445 ("m")))) at{struct_fixed_size_map} "count") <-{ IntOp size_t }
          LocInfoE loc_446 ((LocInfoE loc_447 (use{IntOp size_t} (LocInfoE loc_448 ((LocInfoE loc_449 (!{PtrOp} (LocInfoE loc_450 ("m")))) at{struct_fixed_size_map} "count")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_451 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_451 (i2v 1 i32))))) ;
        locinfo: loc_406 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_406 ;
        Goto "#1"
      ]> ∅)))))
    )
  }

  /- Definition of function [fsm_get]. -/
  def impl_fsm_get (global_fsm_probe : loc): function := {
    f_args := [
      ("m", void*),
      ("key", it_layout size_t)
    ],
    f_local_vars := [
      ("item", void*),
      ("slot_idx", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "slot_idx" <-{ IntOp size_t }
          LocInfoE loc_534 (Call (LocInfoE loc_536 (global_fsm_probe)) [ LocInfoE loc_537 (use{PtrOp} (LocInfoE loc_538 ("m"))) ,
          LocInfoE loc_539 (use{IntOp size_t} (LocInfoE loc_540 ("key"))) ]) ;
        "item" <-{ PtrOp }
          LocInfoE loc_521 (&(LocInfoE loc_523 ((LocInfoE loc_526 (!{PtrOp} (LocInfoE loc_527 ((LocInfoE loc_528 (!{PtrOp} (LocInfoE loc_529 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_530 (use{IntOp size_t} (LocInfoE loc_531 ("slot_idx"))))))) ;
        locinfo: loc_514 ;
        if{IntOp i32, none}: LocInfoE loc_514 ((LocInfoE loc_515 (use{IntOp size_t} (LocInfoE loc_516 ((LocInfoE loc_517 (!{PtrOp} (LocInfoE loc_518 ("item")))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_519 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_520 (i2v 1 i32)))))
        then
        locinfo: loc_502 ;
          Goto "#1"
        else
        locinfo: loc_512 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_502 ;
        Return (LocInfoE loc_503 (&(LocInfoE loc_505 (!{PtrOp} (LocInfoE loc_506 ((LocInfoE loc_507 ((LocInfoE loc_508 ((LocInfoE loc_509 (!{PtrOp} (LocInfoE loc_510 ("item")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "value"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_512 ;
        Return (LocInfoE loc_513 (NULL))
      ]> ∅))
    )
  }

  /- Definition of function [fsm_remove]. -/
  def impl_fsm_remove (global_fsm_probe : loc): function := {
    f_args := [
      ("m", void*),
      ("key", it_layout size_t)
    ],
    f_local_vars := [
      ("item", void*),
      ("removed", void*),
      ("slot_idx", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "slot_idx" <-{ IntOp size_t }
          LocInfoE loc_598 (Call (LocInfoE loc_600 (global_fsm_probe)) [ LocInfoE loc_601 (use{PtrOp} (LocInfoE loc_602 ("m"))) ,
          LocInfoE loc_603 (use{IntOp size_t} (LocInfoE loc_604 ("key"))) ]) ;
        "item" <-{ PtrOp }
          LocInfoE loc_585 (&(LocInfoE loc_587 ((LocInfoE loc_590 (!{PtrOp} (LocInfoE loc_591 ((LocInfoE loc_592 (!{PtrOp} (LocInfoE loc_593 ("m")))) at{struct_fixed_size_map} "items")))) at_offset{layout_of struct_item, PtrOp, IntOp size_t} (LocInfoE loc_594 (use{IntOp size_t} (LocInfoE loc_595 ("slot_idx"))))))) ;
        locinfo: loc_578 ;
        if{IntOp i32, none}: LocInfoE loc_578 ((LocInfoE loc_579 (use{IntOp size_t} (LocInfoE loc_580 ((LocInfoE loc_581 (!{PtrOp} (LocInfoE loc_582 ("item")))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_583 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_584 (i2v 1 i32)))))
        then
        locinfo: loc_550 ;
          Goto "#1"
        else
        locinfo: loc_576 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_550 ;
        LocInfoE loc_568 ("removed") <-{ PtrOp }
          LocInfoE loc_569 (use{PtrOp} (LocInfoE loc_570 ((LocInfoE loc_571 ((LocInfoE loc_572 ((LocInfoE loc_573 (!{PtrOp} (LocInfoE loc_574 ("item")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "value"))) ;
        locinfo: loc_551 ;
        LocInfoE loc_563 ((LocInfoE loc_564 (!{PtrOp} (LocInfoE loc_565 ("item")))) at{struct_item} "tag") <-{ IntOp size_t }
          LocInfoE loc_566 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_567 (i2v 2 i32))) ;
        locinfo: loc_552 ;
        LocInfoE loc_556 ((LocInfoE loc_557 ((LocInfoE loc_558 ((LocInfoE loc_559 (!{PtrOp} (LocInfoE loc_560 ("item")))) at{struct_item} "u")) at_union{union_item_union} "tombstone")) at{struct_tombstone} "key") <-{ IntOp size_t }
          LocInfoE loc_561 (use{IntOp size_t} (LocInfoE loc_562 ("key"))) ;
        locinfo: loc_553 ;
        Return (LocInfoE loc_554 (use{PtrOp} (LocInfoE loc_555 ("removed"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_576 ;
        Return (LocInfoE loc_577 (NULL))
      ]> ∅))
    )
  }

  /- Definition of function [compute_min_count]. -/
  def impl_compute_min_count : function := {
    f_args := [
      ("len", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_609 ;
        Return (LocInfoE loc_610 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_610 (i2v 2 i32))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.mutable_map.generated_code
