import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t03_list.generated_code
/- Generated from [tutorial/t03_list.c]. -/
section code
  def file_0 : String := "tutorial/t03_list.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 179 4 179 25
  def loc_12 : location_info := LocationInfo file_0 180 4 180 43
  def loc_13 : location_info := LocationInfo file_0 181 4 181 43
  def loc_14 : location_info := LocationInfo file_0 182 4 182 43
  def loc_15 : location_info := LocationInfo file_0 184 4 184 28
  def loc_16 : location_info := LocationInfo file_0 186 4 186 15
  def loc_17 : location_info := LocationInfo file_0 187 4 187 15
  def loc_18 : location_info := LocationInfo file_0 188 4 188 15
  def loc_19 : location_info := LocationInfo file_0 190 4 190 29
  def loc_20 : location_info := LocationInfo file_0 191 4 191 29
  def loc_21 : location_info := LocationInfo file_0 192 4 192 29
  def loc_22 : location_info := LocationInfo file_0 194 4 194 29
  def loc_23 : location_info := LocationInfo file_0 196 4 196 25
  def loc_24 : location_info := LocationInfo file_0 198 4 198 29
  def loc_25 : location_info := LocationInfo file_0 200 4 200 23
  def loc_26 : location_info := LocationInfo file_0 201 4 201 23
  def loc_27 : location_info := LocationInfo file_0 202 4 202 23
  def loc_28 : location_info := LocationInfo file_0 204 4 204 28
  def loc_29 : location_info := LocationInfo file_0 206 4 206 32
  def loc_30 : location_info := LocationInfo file_0 207 4 207 32
  def loc_31 : location_info := LocationInfo file_0 208 4 208 32
  def loc_32 : location_info := LocationInfo file_0 210 4 210 33
  def loc_33 : location_info := LocationInfo file_0 211 4 211 33
  def loc_34 : location_info := LocationInfo file_0 212 4 212 33
  def loc_35 : location_info := LocationInfo file_0 212 4 212 9
  def loc_36 : location_info := LocationInfo file_0 212 4 212 9
  def loc_37 : location_info := LocationInfo file_0 212 10 212 24
  def loc_38 : location_info := LocationInfo file_0 212 26 212 31
  def loc_39 : location_info := LocationInfo file_0 212 26 212 31
  def loc_40 : location_info := LocationInfo file_0 211 4 211 9
  def loc_41 : location_info := LocationInfo file_0 211 4 211 9
  def loc_42 : location_info := LocationInfo file_0 211 10 211 24
  def loc_43 : location_info := LocationInfo file_0 211 26 211 31
  def loc_44 : location_info := LocationInfo file_0 211 26 211 31
  def loc_45 : location_info := LocationInfo file_0 210 4 210 9
  def loc_46 : location_info := LocationInfo file_0 210 4 210 9
  def loc_47 : location_info := LocationInfo file_0 210 10 210 24
  def loc_48 : location_info := LocationInfo file_0 210 26 210 31
  def loc_49 : location_info := LocationInfo file_0 210 26 210 31
  def loc_50 : location_info := LocationInfo file_0 208 11 208 30
  def loc_51 : location_info := LocationInfo file_0 208 11 208 17
  def loc_52 : location_info := LocationInfo file_0 208 11 208 17
  def loc_53 : location_info := LocationInfo file_0 208 12 208 17
  def loc_54 : location_info := LocationInfo file_0 208 12 208 17
  def loc_55 : location_info := LocationInfo file_0 208 21 208 30
  def loc_56 : location_info := LocationInfo file_0 208 29 208 30
  def loc_57 : location_info := LocationInfo file_0 207 11 207 30
  def loc_58 : location_info := LocationInfo file_0 207 11 207 17
  def loc_59 : location_info := LocationInfo file_0 207 11 207 17
  def loc_60 : location_info := LocationInfo file_0 207 12 207 17
  def loc_61 : location_info := LocationInfo file_0 207 12 207 17
  def loc_62 : location_info := LocationInfo file_0 207 21 207 30
  def loc_63 : location_info := LocationInfo file_0 207 29 207 30
  def loc_64 : location_info := LocationInfo file_0 206 11 206 30
  def loc_65 : location_info := LocationInfo file_0 206 11 206 17
  def loc_66 : location_info := LocationInfo file_0 206 11 206 17
  def loc_67 : location_info := LocationInfo file_0 206 12 206 17
  def loc_68 : location_info := LocationInfo file_0 206 12 206 17
  def loc_69 : location_info := LocationInfo file_0 206 21 206 30
  def loc_70 : location_info := LocationInfo file_0 206 29 206 30
  def loc_71 : location_info := LocationInfo file_0 204 11 204 26
  def loc_72 : location_info := LocationInfo file_0 204 11 204 19
  def loc_73 : location_info := LocationInfo file_0 204 11 204 19
  def loc_74 : location_info := LocationInfo file_0 204 20 204 25
  def loc_75 : location_info := LocationInfo file_0 204 21 204 25
  def loc_76 : location_info := LocationInfo file_0 202 4 202 9
  def loc_77 : location_info := LocationInfo file_0 202 12 202 22
  def loc_78 : location_info := LocationInfo file_0 202 12 202 15
  def loc_79 : location_info := LocationInfo file_0 202 12 202 15
  def loc_80 : location_info := LocationInfo file_0 202 16 202 21
  def loc_81 : location_info := LocationInfo file_0 202 17 202 21
  def loc_82 : location_info := LocationInfo file_0 201 4 201 9
  def loc_83 : location_info := LocationInfo file_0 201 12 201 22
  def loc_84 : location_info := LocationInfo file_0 201 12 201 15
  def loc_85 : location_info := LocationInfo file_0 201 12 201 15
  def loc_86 : location_info := LocationInfo file_0 201 16 201 21
  def loc_87 : location_info := LocationInfo file_0 201 17 201 21
  def loc_88 : location_info := LocationInfo file_0 200 4 200 9
  def loc_89 : location_info := LocationInfo file_0 200 12 200 22
  def loc_90 : location_info := LocationInfo file_0 200 12 200 15
  def loc_91 : location_info := LocationInfo file_0 200 12 200 15
  def loc_92 : location_info := LocationInfo file_0 200 16 200 21
  def loc_93 : location_info := LocationInfo file_0 200 17 200 21
  def loc_94 : location_info := LocationInfo file_0 198 11 198 27
  def loc_95 : location_info := LocationInfo file_0 198 11 198 17
  def loc_96 : location_info := LocationInfo file_0 198 11 198 17
  def loc_97 : location_info := LocationInfo file_0 198 18 198 23
  def loc_98 : location_info := LocationInfo file_0 198 19 198 23
  def loc_99 : location_info := LocationInfo file_0 198 25 198 26
  def loc_100 : location_info := LocationInfo file_0 196 4 196 8
  def loc_101 : location_info := LocationInfo file_0 196 11 196 24
  def loc_102 : location_info := LocationInfo file_0 196 11 196 18
  def loc_103 : location_info := LocationInfo file_0 196 11 196 18
  def loc_104 : location_info := LocationInfo file_0 196 19 196 23
  def loc_105 : location_info := LocationInfo file_0 196 19 196 23
  def loc_106 : location_info := LocationInfo file_0 194 11 194 27
  def loc_107 : location_info := LocationInfo file_0 194 11 194 17
  def loc_108 : location_info := LocationInfo file_0 194 11 194 17
  def loc_109 : location_info := LocationInfo file_0 194 18 194 23
  def loc_110 : location_info := LocationInfo file_0 194 19 194 23
  def loc_111 : location_info := LocationInfo file_0 194 25 194 26
  def loc_112 : location_info := LocationInfo file_0 192 4 192 8
  def loc_113 : location_info := LocationInfo file_0 192 11 192 28
  def loc_114 : location_info := LocationInfo file_0 192 11 192 15
  def loc_115 : location_info := LocationInfo file_0 192 11 192 15
  def loc_116 : location_info := LocationInfo file_0 192 16 192 20
  def loc_117 : location_info := LocationInfo file_0 192 16 192 20
  def loc_118 : location_info := LocationInfo file_0 192 22 192 27
  def loc_119 : location_info := LocationInfo file_0 192 22 192 27
  def loc_120 : location_info := LocationInfo file_0 191 4 191 8
  def loc_121 : location_info := LocationInfo file_0 191 11 191 28
  def loc_122 : location_info := LocationInfo file_0 191 11 191 15
  def loc_123 : location_info := LocationInfo file_0 191 11 191 15
  def loc_124 : location_info := LocationInfo file_0 191 16 191 20
  def loc_125 : location_info := LocationInfo file_0 191 16 191 20
  def loc_126 : location_info := LocationInfo file_0 191 22 191 27
  def loc_127 : location_info := LocationInfo file_0 191 22 191 27
  def loc_128 : location_info := LocationInfo file_0 190 4 190 8
  def loc_129 : location_info := LocationInfo file_0 190 11 190 28
  def loc_130 : location_info := LocationInfo file_0 190 11 190 15
  def loc_131 : location_info := LocationInfo file_0 190 11 190 15
  def loc_132 : location_info := LocationInfo file_0 190 16 190 20
  def loc_133 : location_info := LocationInfo file_0 190 16 190 20
  def loc_134 : location_info := LocationInfo file_0 190 22 190 27
  def loc_135 : location_info := LocationInfo file_0 190 22 190 27
  def loc_136 : location_info := LocationInfo file_0 188 4 188 10
  def loc_137 : location_info := LocationInfo file_0 188 5 188 10
  def loc_138 : location_info := LocationInfo file_0 188 5 188 10
  def loc_139 : location_info := LocationInfo file_0 188 13 188 14
  def loc_140 : location_info := LocationInfo file_0 187 4 187 10
  def loc_141 : location_info := LocationInfo file_0 187 5 187 10
  def loc_142 : location_info := LocationInfo file_0 187 5 187 10
  def loc_143 : location_info := LocationInfo file_0 187 13 187 14
  def loc_144 : location_info := LocationInfo file_0 186 4 186 10
  def loc_145 : location_info := LocationInfo file_0 186 5 186 10
  def loc_146 : location_info := LocationInfo file_0 186 5 186 10
  def loc_147 : location_info := LocationInfo file_0 186 13 186 14
  def loc_148 : location_info := LocationInfo file_0 184 11 184 26
  def loc_149 : location_info := LocationInfo file_0 184 11 184 19
  def loc_150 : location_info := LocationInfo file_0 184 11 184 19
  def loc_151 : location_info := LocationInfo file_0 184 20 184 25
  def loc_152 : location_info := LocationInfo file_0 184 21 184 25
  def loc_153 : location_info := LocationInfo file_0 182 20 182 42
  def loc_154 : location_info := LocationInfo file_0 182 20 182 26
  def loc_155 : location_info := LocationInfo file_0 182 20 182 26
  def loc_156 : location_info := LocationInfo file_0 182 27 182 41
  def loc_159 : location_info := LocationInfo file_0 181 20 181 42
  def loc_160 : location_info := LocationInfo file_0 181 20 181 26
  def loc_161 : location_info := LocationInfo file_0 181 20 181 26
  def loc_162 : location_info := LocationInfo file_0 181 27 181 41
  def loc_165 : location_info := LocationInfo file_0 180 20 180 42
  def loc_166 : location_info := LocationInfo file_0 180 20 180 26
  def loc_167 : location_info := LocationInfo file_0 180 20 180 26
  def loc_168 : location_info := LocationInfo file_0 180 27 180 41
  def loc_171 : location_info := LocationInfo file_0 179 18 179 24
  def loc_172 : location_info := LocationInfo file_0 179 18 179 22
  def loc_173 : location_info := LocationInfo file_0 179 18 179 22
  def loc_178 : location_info := LocationInfo file_0 36 4 36 26
  def loc_179 : location_info := LocationInfo file_0 36 11 36 25
  def loc_182 : location_info := LocationInfo file_0 44 4 44 32
  def loc_183 : location_info := LocationInfo file_0 44 11 44 31
  def loc_184 : location_info := LocationInfo file_0 44 11 44 13
  def loc_185 : location_info := LocationInfo file_0 44 11 44 13
  def loc_186 : location_info := LocationInfo file_0 44 12 44 13
  def loc_187 : location_info := LocationInfo file_0 44 12 44 13
  def loc_188 : location_info := LocationInfo file_0 44 17 44 31
  def loc_191 : location_info := LocationInfo file_0 52 4 52 52
  def loc_192 : location_info := LocationInfo file_0 53 4 53 19
  def loc_193 : location_info := LocationInfo file_0 54 4 54 19
  def loc_194 : location_info := LocationInfo file_0 55 4 55 16
  def loc_195 : location_info := LocationInfo file_0 55 11 55 15
  def loc_196 : location_info := LocationInfo file_0 55 11 55 15
  def loc_197 : location_info := LocationInfo file_0 54 4 54 14
  def loc_198 : location_info := LocationInfo file_0 54 4 54 8
  def loc_199 : location_info := LocationInfo file_0 54 4 54 8
  def loc_200 : location_info := LocationInfo file_0 54 17 54 18
  def loc_201 : location_info := LocationInfo file_0 54 17 54 18
  def loc_202 : location_info := LocationInfo file_0 53 4 53 14
  def loc_203 : location_info := LocationInfo file_0 53 4 53 8
  def loc_204 : location_info := LocationInfo file_0 53 4 53 8
  def loc_205 : location_info := LocationInfo file_0 53 17 53 18
  def loc_206 : location_info := LocationInfo file_0 53 17 53 18
  def loc_207 : location_info := LocationInfo file_0 52 24 52 51
  def loc_208 : location_info := LocationInfo file_0 52 24 52 30
  def loc_209 : location_info := LocationInfo file_0 52 24 52 30
  def loc_210 : location_info := LocationInfo file_0 52 31 52 50
  def loc_215 : location_info := LocationInfo file_0 64 2 66 3
  def loc_216 : location_info := LocationInfo file_0 67 2 67 25
  def loc_217 : location_info := LocationInfo file_0 68 2 68 25
  def loc_218 : location_info := LocationInfo file_0 69 2 69 18
  def loc_219 : location_info := LocationInfo file_0 70 2 70 35
  def loc_220 : location_info := LocationInfo file_0 71 2 71 13
  def loc_221 : location_info := LocationInfo file_0 71 9 71 12
  def loc_222 : location_info := LocationInfo file_0 71 9 71 12
  def loc_223 : location_info := LocationInfo file_0 70 2 70 7
  def loc_224 : location_info := LocationInfo file_0 70 2 70 7
  def loc_225 : location_info := LocationInfo file_0 70 8 70 27
  def loc_226 : location_info := LocationInfo file_0 70 29 70 33
  def loc_227 : location_info := LocationInfo file_0 70 29 70 33
  def loc_228 : location_info := LocationInfo file_0 69 2 69 4
  def loc_229 : location_info := LocationInfo file_0 69 3 69 4
  def loc_230 : location_info := LocationInfo file_0 69 3 69 4
  def loc_231 : location_info := LocationInfo file_0 69 7 69 17
  def loc_232 : location_info := LocationInfo file_0 69 7 69 17
  def loc_233 : location_info := LocationInfo file_0 69 7 69 11
  def loc_234 : location_info := LocationInfo file_0 69 7 69 11
  def loc_235 : location_info := LocationInfo file_0 68 14 68 24
  def loc_236 : location_info := LocationInfo file_0 68 14 68 24
  def loc_237 : location_info := LocationInfo file_0 68 14 68 18
  def loc_238 : location_info := LocationInfo file_0 68 14 68 18
  def loc_241 : location_info := LocationInfo file_0 67 22 67 24
  def loc_242 : location_info := LocationInfo file_0 67 22 67 24
  def loc_243 : location_info := LocationInfo file_0 67 23 67 24
  def loc_244 : location_info := LocationInfo file_0 67 23 67 24
  def loc_247 : location_info := LocationInfo file_0 64 28 66 3
  def loc_248 : location_info := LocationInfo file_0 65 6 65 28
  def loc_249 : location_info := LocationInfo file_0 65 13 65 27
  def loc_250 : location_info := LocationInfo file_0 64 2 66 3
  def loc_251 : location_info := LocationInfo file_0 64 6 64 26
  def loc_252 : location_info := LocationInfo file_0 64 6 64 8
  def loc_253 : location_info := LocationInfo file_0 64 6 64 8
  def loc_254 : location_info := LocationInfo file_0 64 7 64 8
  def loc_255 : location_info := LocationInfo file_0 64 7 64 8
  def loc_256 : location_info := LocationInfo file_0 64 12 64 26
  def loc_259 : location_info := LocationInfo file_0 78 4 78 16
  def loc_260 : location_info := LocationInfo file_0 79 4 79 23
  def loc_261 : location_info := LocationInfo file_0 83 4 88 5
  def loc_262 : location_info := LocationInfo file_0 89 4 89 13
  def loc_263 : location_info := LocationInfo file_0 89 11 89 12
  def loc_264 : location_info := LocationInfo file_0 89 11 89 12
  def loc_265 : location_info := LocationInfo file_0 83 32 88 5
  def loc_266 : location_info := LocationInfo file_0 84 8 84 20
  def loc_267 : location_info := LocationInfo file_0 85 8 85 20
  def loc_268 : location_info := LocationInfo file_0 86 8 86 14
  def loc_269 : location_info := LocationInfo file_0 87 8 87 14
  def loc_270 : location_info := LocationInfo file_0 87 8 87 9
  def loc_271 : location_info := LocationInfo file_0 87 12 87 13
  def loc_272 : location_info := LocationInfo file_0 87 12 87 13
  def loc_273 : location_info := LocationInfo file_0 86 8 86 9
  def loc_274 : location_info := LocationInfo file_0 86 12 86 13
  def loc_275 : location_info := LocationInfo file_0 86 12 86 13
  def loc_276 : location_info := LocationInfo file_0 85 8 85 15
  def loc_277 : location_info := LocationInfo file_0 85 8 85 9
  def loc_278 : location_info := LocationInfo file_0 85 8 85 9
  def loc_279 : location_info := LocationInfo file_0 85 18 85 19
  def loc_280 : location_info := LocationInfo file_0 85 18 85 19
  def loc_281 : location_info := LocationInfo file_0 84 8 84 9
  def loc_282 : location_info := LocationInfo file_0 84 12 84 19
  def loc_283 : location_info := LocationInfo file_0 84 12 84 19
  def loc_284 : location_info := LocationInfo file_0 84 12 84 13
  def loc_285 : location_info := LocationInfo file_0 84 12 84 13
  def loc_286 : location_info := LocationInfo file_0 83 11 83 30
  def loc_287 : location_info := LocationInfo file_0 83 11 83 12
  def loc_288 : location_info := LocationInfo file_0 83 11 83 12
  def loc_289 : location_info := LocationInfo file_0 83 16 83 30
  def loc_290 : location_info := LocationInfo file_0 79 4 79 5
  def loc_291 : location_info := LocationInfo file_0 79 8 79 22
  def loc_294 : location_info := LocationInfo file_0 98 2 98 17
  def loc_295 : location_info := LocationInfo file_0 102 2 105 3
  def loc_296 : location_info := LocationInfo file_0 106 2 106 13
  def loc_297 : location_info := LocationInfo file_0 106 9 106 12
  def loc_298 : location_info := LocationInfo file_0 106 9 106 12
  def loc_299 : location_info := LocationInfo file_0 102 31 105 3
  def loc_300 : location_info := LocationInfo file_0 103 4 103 20
  def loc_301 : location_info := LocationInfo file_0 104 4 104 13
  def loc_302 : location_info := LocationInfo file_0 104 4 104 7
  def loc_303 : location_info := LocationInfo file_0 104 4 104 13
  def loc_304 : location_info := LocationInfo file_0 104 4 104 13
  def loc_305 : location_info := LocationInfo file_0 104 4 104 7
  def loc_306 : location_info := LocationInfo file_0 104 11 104 12
  def loc_307 : location_info := LocationInfo file_0 103 4 103 5
  def loc_308 : location_info := LocationInfo file_0 103 8 103 19
  def loc_309 : location_info := LocationInfo file_0 103 9 103 19
  def loc_310 : location_info := LocationInfo file_0 103 9 103 13
  def loc_311 : location_info := LocationInfo file_0 103 9 103 13
  def loc_312 : location_info := LocationInfo file_0 103 11 103 12
  def loc_313 : location_info := LocationInfo file_0 103 11 103 12
  def loc_314 : location_info := LocationInfo file_0 102 9 102 29
  def loc_315 : location_info := LocationInfo file_0 102 9 102 11
  def loc_316 : location_info := LocationInfo file_0 102 9 102 11
  def loc_317 : location_info := LocationInfo file_0 102 10 102 11
  def loc_318 : location_info := LocationInfo file_0 102 10 102 11
  def loc_319 : location_info := LocationInfo file_0 102 15 102 29
  def loc_320 : location_info := LocationInfo file_0 98 15 98 16
  def loc_325 : location_info := LocationInfo file_0 115 2 117 3
  def loc_326 : location_info := LocationInfo file_0 118 2 118 37
  def loc_327 : location_info := LocationInfo file_0 118 9 118 36
  def loc_328 : location_info := LocationInfo file_0 118 9 118 32
  def loc_329 : location_info := LocationInfo file_0 118 9 118 23
  def loc_330 : location_info := LocationInfo file_0 118 9 118 23
  def loc_331 : location_info := LocationInfo file_0 118 24 118 31
  def loc_332 : location_info := LocationInfo file_0 118 24 118 31
  def loc_333 : location_info := LocationInfo file_0 118 24 118 25
  def loc_334 : location_info := LocationInfo file_0 118 24 118 25
  def loc_335 : location_info := LocationInfo file_0 118 35 118 36
  def loc_336 : location_info := LocationInfo file_0 115 26 117 3
  def loc_337 : location_info := LocationInfo file_0 116 4 116 13
  def loc_338 : location_info := LocationInfo file_0 116 11 116 12
  def loc_339 : location_info := LocationInfo file_0 115 2 117 3
  def loc_340 : location_info := LocationInfo file_0 115 5 115 24
  def loc_341 : location_info := LocationInfo file_0 115 5 115 6
  def loc_342 : location_info := LocationInfo file_0 115 5 115 6
  def loc_343 : location_info := LocationInfo file_0 115 10 115 24
  def loc_346 : location_info := LocationInfo file_0 127 2 127 17
  def loc_347 : location_info := LocationInfo file_0 131 2 134 3
  def loc_348 : location_info := LocationInfo file_0 135 2 135 13
  def loc_349 : location_info := LocationInfo file_0 135 9 135 12
  def loc_350 : location_info := LocationInfo file_0 135 9 135 12
  def loc_351 : location_info := LocationInfo file_0 131 30 134 3
  def loc_352 : location_info := LocationInfo file_0 132 4 132 16
  def loc_353 : location_info := LocationInfo file_0 133 4 133 13
  def loc_354 : location_info := LocationInfo file_0 133 4 133 7
  def loc_355 : location_info := LocationInfo file_0 133 4 133 13
  def loc_356 : location_info := LocationInfo file_0 133 4 133 13
  def loc_357 : location_info := LocationInfo file_0 133 4 133 7
  def loc_358 : location_info := LocationInfo file_0 133 11 133 12
  def loc_359 : location_info := LocationInfo file_0 132 4 132 5
  def loc_360 : location_info := LocationInfo file_0 132 8 132 15
  def loc_361 : location_info := LocationInfo file_0 132 8 132 15
  def loc_362 : location_info := LocationInfo file_0 132 8 132 9
  def loc_363 : location_info := LocationInfo file_0 132 8 132 9
  def loc_364 : location_info := LocationInfo file_0 131 9 131 28
  def loc_365 : location_info := LocationInfo file_0 131 9 131 10
  def loc_366 : location_info := LocationInfo file_0 131 9 131 10
  def loc_367 : location_info := LocationInfo file_0 131 14 131 28
  def loc_368 : location_info := LocationInfo file_0 127 15 127 16
  def loc_373 : location_info := LocationInfo file_0 142 2 142 19
  def loc_374 : location_info := LocationInfo file_0 146 2 148 3
  def loc_375 : location_info := LocationInfo file_0 149 2 149 12
  def loc_376 : location_info := LocationInfo file_0 149 2 149 6
  def loc_377 : location_info := LocationInfo file_0 149 3 149 6
  def loc_378 : location_info := LocationInfo file_0 149 3 149 6
  def loc_379 : location_info := LocationInfo file_0 149 9 149 11
  def loc_380 : location_info := LocationInfo file_0 149 9 149 11
  def loc_381 : location_info := LocationInfo file_0 146 31 148 3
  def loc_382 : location_info := LocationInfo file_0 147 4 147 26
  def loc_383 : location_info := LocationInfo file_0 147 4 147 7
  def loc_384 : location_info := LocationInfo file_0 147 10 147 25
  def loc_385 : location_info := LocationInfo file_0 147 11 147 25
  def loc_386 : location_info := LocationInfo file_0 147 12 147 18
  def loc_387 : location_info := LocationInfo file_0 147 12 147 18
  def loc_388 : location_info := LocationInfo file_0 147 14 147 17
  def loc_389 : location_info := LocationInfo file_0 147 14 147 17
  def loc_390 : location_info := LocationInfo file_0 146 8 146 30
  def loc_391 : location_info := LocationInfo file_0 146 8 146 12
  def loc_392 : location_info := LocationInfo file_0 146 8 146 12
  def loc_393 : location_info := LocationInfo file_0 146 9 146 12
  def loc_394 : location_info := LocationInfo file_0 146 9 146 12
  def loc_395 : location_info := LocationInfo file_0 146 16 146 30
  def loc_396 : location_info := LocationInfo file_0 142 16 142 18
  def loc_397 : location_info := LocationInfo file_0 142 16 142 18
  def loc_402 : location_info := LocationInfo file_0 159 4 159 21
  def loc_403 : location_info := LocationInfo file_0 164 4 173 5
  def loc_404 : location_info := LocationInfo file_0 174 4 174 13
  def loc_405 : location_info := LocationInfo file_0 174 11 174 12
  def loc_406 : location_info := LocationInfo file_0 164 35 173 5
  def loc_407 : location_info := LocationInfo file_0 165 8 165 27
  def loc_408 : location_info := LocationInfo file_0 167 8 167 33
  def loc_409 : location_info := LocationInfo file_0 168 8 170 9
  def loc_410 : location_info := LocationInfo file_0 172 8 172 26
  def loc_411 : location_info := LocationInfo file_0 172 8 172 12
  def loc_412 : location_info := LocationInfo file_0 172 15 172 25
  def loc_413 : location_info := LocationInfo file_0 172 16 172 25
  def loc_414 : location_info := LocationInfo file_0 172 16 172 19
  def loc_415 : location_info := LocationInfo file_0 172 16 172 19
  def loc_416 : location_info := LocationInfo file_0 168 23 170 9
  def loc_417 : location_info := LocationInfo file_0 169 12 169 21
  def loc_418 : location_info := LocationInfo file_0 169 19 169 20
  def loc_419 : location_info := LocationInfo file_0 168 8 170 9
  def loc_420 : location_info := LocationInfo file_0 168 11 168 21
  def loc_421 : location_info := LocationInfo file_0 168 11 168 16
  def loc_422 : location_info := LocationInfo file_0 168 11 168 16
  def loc_423 : location_info := LocationInfo file_0 168 12 168 16
  def loc_424 : location_info := LocationInfo file_0 168 12 168 16
  def loc_425 : location_info := LocationInfo file_0 168 20 168 21
  def loc_426 : location_info := LocationInfo file_0 168 20 168 21
  def loc_427 : location_info := LocationInfo file_0 167 23 167 32
  def loc_428 : location_info := LocationInfo file_0 167 23 167 32
  def loc_429 : location_info := LocationInfo file_0 167 23 167 26
  def loc_430 : location_info := LocationInfo file_0 167 23 167 26
  def loc_433 : location_info := LocationInfo file_0 165 21 165 26
  def loc_434 : location_info := LocationInfo file_0 165 21 165 26
  def loc_435 : location_info := LocationInfo file_0 165 22 165 26
  def loc_436 : location_info := LocationInfo file_0 165 22 165 26
  def loc_439 : location_info := LocationInfo file_0 164 10 164 33
  def loc_440 : location_info := LocationInfo file_0 164 10 164 15
  def loc_441 : location_info := LocationInfo file_0 164 10 164 15
  def loc_442 : location_info := LocationInfo file_0 164 11 164 15
  def loc_443 : location_info := LocationInfo file_0 164 11 164 15
  def loc_444 : location_info := LocationInfo file_0 164 19 164 33
  def loc_445 : location_info := LocationInfo file_0 159 19 159 20
  def loc_446 : location_info := LocationInfo file_0 159 19 159 20
  def loc_451 : location_info := LocationInfo file_0 219 2 219 18
  def loc_452 : location_info := LocationInfo file_0 220 2 220 18
  def loc_453 : location_info := LocationInfo file_0 229 2 234 3
  def loc_454 : location_info := LocationInfo file_0 229 31 234 3
  def loc_455 : location_info := LocationInfo file_0 230 4 230 25
  def loc_456 : location_info := LocationInfo file_0 231 4 231 20
  def loc_457 : location_info := LocationInfo file_0 232 4 232 14
  def loc_458 : location_info := LocationInfo file_0 233 4 233 19
  def loc_459 : location_info := LocationInfo file_0 233 4 233 7
  def loc_460 : location_info := LocationInfo file_0 233 10 233 18
  def loc_461 : location_info := LocationInfo file_0 233 10 233 18
  def loc_462 : location_info := LocationInfo file_0 232 4 232 7
  def loc_463 : location_info := LocationInfo file_0 232 5 232 7
  def loc_464 : location_info := LocationInfo file_0 232 5 232 7
  def loc_465 : location_info := LocationInfo file_0 232 10 232 13
  def loc_466 : location_info := LocationInfo file_0 232 10 232 13
  def loc_467 : location_info := LocationInfo file_0 231 4 231 13
  def loc_468 : location_info := LocationInfo file_0 231 4 231 7
  def loc_469 : location_info := LocationInfo file_0 231 4 231 7
  def loc_470 : location_info := LocationInfo file_0 231 16 231 19
  def loc_471 : location_info := LocationInfo file_0 231 16 231 19
  def loc_472 : location_info := LocationInfo file_0 231 17 231 19
  def loc_473 : location_info := LocationInfo file_0 231 17 231 19
  def loc_474 : location_info := LocationInfo file_0 230 4 230 12
  def loc_475 : location_info := LocationInfo file_0 230 15 230 24
  def loc_476 : location_info := LocationInfo file_0 230 15 230 24
  def loc_477 : location_info := LocationInfo file_0 230 15 230 18
  def loc_478 : location_info := LocationInfo file_0 230 15 230 18
  def loc_479 : location_info := LocationInfo file_0 229 8 229 29
  def loc_480 : location_info := LocationInfo file_0 229 8 229 11
  def loc_481 : location_info := LocationInfo file_0 229 8 229 11
  def loc_482 : location_info := LocationInfo file_0 229 15 229 29
  def loc_483 : location_info := LocationInfo file_0 219 15 219 17
  def loc_484 : location_info := LocationInfo file_0 219 15 219 17

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [list]. -/
  def struct_list : struct_layout := {
    sl_members := [
      (some "head", void*),
      (some "tail", void*)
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

  /- Definition of function [test]. -/
  def impl_test (global_init global_is_empty global_member global_pop global_push global_reverse global_talloc global_tfree : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("list", void*),
      ("elem2", void*),
      ("elem1", void*),
      ("elem3", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "list" <-{ PtrOp }
          LocInfoE loc_171 (Call (LocInfoE loc_173 (global_init)) [  ]) ;
        "elem1" <-{ PtrOp }
          LocInfoE loc_165 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_165 (Call (LocInfoE loc_167 (global_talloc)) [ LocInfoE loc_168 (i2v (it_layout size_t).ly_size size_t) ]))) ;
        "elem2" <-{ PtrOp }
          LocInfoE loc_159 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_159 (Call (LocInfoE loc_161 (global_talloc)) [ LocInfoE loc_162 (i2v (it_layout size_t).ly_size size_t) ]))) ;
        "elem3" <-{ PtrOp }
          LocInfoE loc_153 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_153 (Call (LocInfoE loc_155 (global_talloc)) [ LocInfoE loc_156 (i2v (it_layout size_t).ly_size size_t) ]))) ;
        locinfo: loc_15 ;
        assert{BoolOp}: (LocInfoE loc_148 (Call (LocInfoE loc_150 (global_is_empty)) [ LocInfoE loc_151 (&(LocInfoE loc_152 ("list"))) ])) ;
        locinfo: loc_16 ;
        LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("elem1"))) <-{ IntOp size_t }
          LocInfoE loc_147 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_147 (i2v 1 i32))) ;
        locinfo: loc_17 ;
        LocInfoE loc_141 (!{PtrOp} (LocInfoE loc_142 ("elem2"))) <-{ IntOp size_t }
          LocInfoE loc_143 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_143 (i2v 2 i32))) ;
        locinfo: loc_18 ;
        LocInfoE loc_137 (!{PtrOp} (LocInfoE loc_138 ("elem3"))) <-{ IntOp size_t }
          LocInfoE loc_139 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_139 (i2v 3 i32))) ;
        locinfo: loc_19 ;
        LocInfoE loc_128 ("list") <-{ PtrOp }
          LocInfoE loc_129 (Call (LocInfoE loc_131 (global_push)) [ LocInfoE loc_132 (use{PtrOp} (LocInfoE loc_133 ("list"))) ,
          LocInfoE loc_134 (use{PtrOp} (LocInfoE loc_135 ("elem1"))) ]) ;
        locinfo: loc_20 ;
        LocInfoE loc_120 ("list") <-{ PtrOp }
          LocInfoE loc_121 (Call (LocInfoE loc_123 (global_push)) [ LocInfoE loc_124 (use{PtrOp} (LocInfoE loc_125 ("list"))) ,
          LocInfoE loc_126 (use{PtrOp} (LocInfoE loc_127 ("elem2"))) ]) ;
        locinfo: loc_21 ;
        LocInfoE loc_112 ("list") <-{ PtrOp }
          LocInfoE loc_113 (Call (LocInfoE loc_115 (global_push)) [ LocInfoE loc_116 (use{PtrOp} (LocInfoE loc_117 ("list"))) ,
          LocInfoE loc_118 (use{PtrOp} (LocInfoE loc_119 ("elem3"))) ]) ;
        locinfo: loc_22 ;
        assert{BoolOp}: (LocInfoE loc_106 (Call (LocInfoE loc_108 (global_member)) [ LocInfoE loc_109 (&(LocInfoE loc_110 ("list"))) ,
        LocInfoE loc_111 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_111 (i2v 1 i32))) ])) ;
        locinfo: loc_23 ;
        LocInfoE loc_100 ("list") <-{ PtrOp }
          LocInfoE loc_101 (Call (LocInfoE loc_103 (global_reverse)) [ LocInfoE loc_104 (use{PtrOp} (LocInfoE loc_105 ("list"))) ]) ;
        locinfo: loc_24 ;
        assert{BoolOp}: (LocInfoE loc_94 (Call (LocInfoE loc_96 (global_member)) [ LocInfoE loc_97 (&(LocInfoE loc_98 ("list"))) ,
        LocInfoE loc_99 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_99 (i2v 1 i32))) ])) ;
        locinfo: loc_25 ;
        LocInfoE loc_88 ("elem1") <-{ PtrOp }
          LocInfoE loc_89 (Call (LocInfoE loc_91 (global_pop)) [ LocInfoE loc_92 (&(LocInfoE loc_93 ("list"))) ]) ;
        locinfo: loc_26 ;
        LocInfoE loc_82 ("elem2") <-{ PtrOp }
          LocInfoE loc_83 (Call (LocInfoE loc_85 (global_pop)) [ LocInfoE loc_86 (&(LocInfoE loc_87 ("list"))) ]) ;
        locinfo: loc_27 ;
        LocInfoE loc_76 ("elem3") <-{ PtrOp }
          LocInfoE loc_77 (Call (LocInfoE loc_79 (global_pop)) [ LocInfoE loc_80 (&(LocInfoE loc_81 ("list"))) ]) ;
        locinfo: loc_28 ;
        assert{BoolOp}: (LocInfoE loc_71 (Call (LocInfoE loc_73 (global_is_empty)) [ LocInfoE loc_74 (&(LocInfoE loc_75 ("list"))) ])) ;
        locinfo: loc_29 ;
        assert{IntOp i32}: (LocInfoE loc_64 ((LocInfoE loc_65 (use{IntOp size_t} (LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_68 ("elem1")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_69 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_70 (i2v 1 i32)))))) ;
        locinfo: loc_30 ;
        assert{IntOp i32}: (LocInfoE loc_57 ((LocInfoE loc_58 (use{IntOp size_t} (LocInfoE loc_60 (!{PtrOp} (LocInfoE loc_61 ("elem2")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_62 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_63 (i2v 2 i32)))))) ;
        locinfo: loc_31 ;
        assert{IntOp i32}: (LocInfoE loc_50 ((LocInfoE loc_51 (use{IntOp size_t} (LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("elem3")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_55 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_56 (i2v 3 i32)))))) ;
        locinfo: loc_32 ;
        expr: (LocInfoE loc_32 (Call (LocInfoE loc_46 (global_tfree)) [ LocInfoE loc_47 (i2v (it_layout size_t).ly_size size_t) ,
        LocInfoE loc_48 (use{PtrOp} (LocInfoE loc_49 ("elem1"))) ])) ;
        locinfo: loc_33 ;
        expr: (LocInfoE loc_33 (Call (LocInfoE loc_41 (global_tfree)) [ LocInfoE loc_42 (i2v (it_layout size_t).ly_size size_t) ,
        LocInfoE loc_43 (use{PtrOp} (LocInfoE loc_44 ("elem2"))) ])) ;
        locinfo: loc_34 ;
        expr: (LocInfoE loc_34 (Call (LocInfoE loc_36 (global_tfree)) [ LocInfoE loc_37 (i2v (it_layout size_t).ly_size size_t) ,
        LocInfoE loc_38 (use{PtrOp} (LocInfoE loc_39 ("elem3"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [init]. -/
  def impl_init : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_178 ;
        Return (LocInfoE loc_179 (NULL))
      ]> ∅
    )
  }

  /- Definition of function [is_empty]. -/
  def impl_is_empty : function := {
    f_args := [
      ("l", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_182 ;
        Return (LocInfoE loc_183 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_183 ((LocInfoE loc_184 (use{PtrOp} (LocInfoE loc_186 (!{PtrOp} (LocInfoE loc_187 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_188 (NULL))))))
      ]> ∅
    )
  }

  /- Definition of function [push]. -/
  def impl_push (global_talloc : loc): function := {
    f_args := [
      ("p", void*),
      ("e", void*)
    ],
    f_local_vars := [
      ("node", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "node" <-{ PtrOp }
          LocInfoE loc_207 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_207 (Call (LocInfoE loc_209 (global_talloc)) [ LocInfoE loc_210 (i2v (layout_of struct_list).ly_size size_t) ]))) ;
        locinfo: loc_192 ;
        LocInfoE loc_202 ((LocInfoE loc_203 (!{PtrOp} (LocInfoE loc_204 ("node")))) at{struct_list} "head") <-{ PtrOp }
          LocInfoE loc_205 (use{PtrOp} (LocInfoE loc_206 ("e"))) ;
        locinfo: loc_193 ;
        LocInfoE loc_197 ((LocInfoE loc_198 (!{PtrOp} (LocInfoE loc_199 ("node")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_200 (use{PtrOp} (LocInfoE loc_201 ("p"))) ;
        locinfo: loc_194 ;
        Return (LocInfoE loc_195 (use{PtrOp} (LocInfoE loc_196 ("node"))))
      ]> ∅
    )
  }

  /- Definition of function [pop]. -/
  def impl_pop (global_tfree : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("node", void*),
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_251 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_251 ((LocInfoE loc_252 (use{PtrOp} (LocInfoE loc_254 (!{PtrOp} (LocInfoE loc_255 ("p")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_256 (NULL)))
        then
        locinfo: loc_248 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "node" <-{ PtrOp }
          LocInfoE loc_241 (use{PtrOp} (LocInfoE loc_243 (!{PtrOp} (LocInfoE loc_244 ("p"))))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_235 (use{PtrOp} (LocInfoE loc_236 ((LocInfoE loc_237 (!{PtrOp} (LocInfoE loc_238 ("node")))) at{struct_list} "head"))) ;
        locinfo: loc_218 ;
        LocInfoE loc_229 (!{PtrOp} (LocInfoE loc_230 ("p"))) <-{ PtrOp }
          LocInfoE loc_231 (use{PtrOp} (LocInfoE loc_232 ((LocInfoE loc_233 (!{PtrOp} (LocInfoE loc_234 ("node")))) at{struct_list} "tail"))) ;
        locinfo: loc_219 ;
        expr: (LocInfoE loc_219 (Call (LocInfoE loc_224 (global_tfree)) [ LocInfoE loc_225 (i2v (layout_of struct_list).ly_size size_t) ,
        LocInfoE loc_226 (use{PtrOp} (LocInfoE loc_227 ("node"))) ])) ;
        locinfo: loc_220 ;
        Return (LocInfoE loc_221 (use{PtrOp} (LocInfoE loc_222 ("ret"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_248 ;
        Return (LocInfoE loc_249 (NULL))
      ]> (
      <[ "#3" :=
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [reverse]. -/
  def impl_reverse : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("w", void*),
      ("t", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_260 ;
        LocInfoE loc_290 ("w") <-{ PtrOp } LocInfoE loc_291 (NULL) ;
        locinfo: loc_261 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_286 ;
        if{IntOp i32, none}: LocInfoE loc_286 ((LocInfoE loc_287 (use{PtrOp} (LocInfoE loc_288 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_289 (NULL)))
        then
        locinfo: loc_266 ;
          Goto "#2"
        else
        locinfo: loc_262 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_266 ;
        LocInfoE loc_281 ("t") <-{ PtrOp }
          LocInfoE loc_282 (use{PtrOp} (LocInfoE loc_283 ((LocInfoE loc_284 (!{PtrOp} (LocInfoE loc_285 ("p")))) at{struct_list} "tail"))) ;
        locinfo: loc_267 ;
        LocInfoE loc_276 ((LocInfoE loc_277 (!{PtrOp} (LocInfoE loc_278 ("p")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_279 (use{PtrOp} (LocInfoE loc_280 ("w"))) ;
        locinfo: loc_268 ;
        LocInfoE loc_273 ("w") <-{ PtrOp }
          LocInfoE loc_274 (use{PtrOp} (LocInfoE loc_275 ("p"))) ;
        locinfo: loc_269 ;
        LocInfoE loc_270 ("p") <-{ PtrOp }
          LocInfoE loc_271 (use{PtrOp} (LocInfoE loc_272 ("t"))) ;
        locinfo: loc_261 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_262 ;
        Return (LocInfoE loc_263 (use{PtrOp} (LocInfoE loc_264 ("w"))))
      ]> ∅)))
    )
  }

  /- Definition of function [length]. -/
  def impl_length : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("len", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "len" <-{ IntOp size_t }
          LocInfoE loc_320 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_320 (i2v 0 i32))) ;
        locinfo: loc_295 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_314 ;
        if{IntOp i32, none}: LocInfoE loc_314 ((LocInfoE loc_315 (use{PtrOp} (LocInfoE loc_317 (!{PtrOp} (LocInfoE loc_318 ("p")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_319 (NULL)))
        then
        locinfo: loc_300 ;
          Goto "#2"
        else
        locinfo: loc_296 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_300 ;
        LocInfoE loc_307 ("p") <-{ PtrOp }
          LocInfoE loc_308 (&(LocInfoE loc_309 ((LocInfoE loc_310 (!{PtrOp} (LocInfoE loc_312 (!{PtrOp} (LocInfoE loc_313 ("p")))))) at{struct_list} "tail"))) ;
        locinfo: loc_301 ;
        LocInfoE loc_302 ("len") <-{ IntOp size_t }
          LocInfoE loc_303 ((LocInfoE loc_304 (use{IntOp size_t} (LocInfoE loc_305 ("len")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_306 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_306 (i2v 1 i32))))) ;
        locinfo: loc_295 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_296 ;
        Return (LocInfoE loc_297 (use{IntOp size_t} (LocInfoE loc_298 ("len"))))
      ]> ∅)))
    )
  }

  /- Definition of function [length_val_rec]. -/
  def impl_length_val_rec (global_length_val_rec : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_340 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_340 ((LocInfoE loc_341 (use{PtrOp} (LocInfoE loc_342 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_343 (NULL)))
        then
        locinfo: loc_337 ;
          Goto "#2"
        else
        locinfo: loc_326 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_326 ;
        Return (LocInfoE loc_327 ((LocInfoE loc_328 (Call (LocInfoE loc_330 (global_length_val_rec)) [ LocInfoE loc_331 (use{PtrOp} (LocInfoE loc_332 ((LocInfoE loc_333 (!{PtrOp} (LocInfoE loc_334 ("p")))) at{struct_list} "tail"))) ])) +{IntOp size_t, IntOp size_t} (LocInfoE loc_335 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_335 (i2v 1 i32))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_337 ;
        Return (LocInfoE loc_338 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_338 (i2v 0 i32))))
      ]> (
      <[ "#3" :=
        locinfo: loc_326 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [length_val]. -/
  def impl_length_val : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("len", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "len" <-{ IntOp size_t }
          LocInfoE loc_368 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_368 (i2v 0 i32))) ;
        locinfo: loc_347 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_364 ;
        if{IntOp i32, none}: LocInfoE loc_364 ((LocInfoE loc_365 (use{PtrOp} (LocInfoE loc_366 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_367 (NULL)))
        then
        locinfo: loc_352 ;
          Goto "#2"
        else
        locinfo: loc_348 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_352 ;
        LocInfoE loc_359 ("p") <-{ PtrOp }
          LocInfoE loc_360 (use{PtrOp} (LocInfoE loc_361 ((LocInfoE loc_362 (!{PtrOp} (LocInfoE loc_363 ("p")))) at{struct_list} "tail"))) ;
        locinfo: loc_353 ;
        LocInfoE loc_354 ("len") <-{ IntOp size_t }
          LocInfoE loc_355 ((LocInfoE loc_356 (use{IntOp size_t} (LocInfoE loc_357 ("len")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_358 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_358 (i2v 1 i32))))) ;
        locinfo: loc_347 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_348 ;
        Return (LocInfoE loc_349 (use{IntOp size_t} (LocInfoE loc_350 ("len"))))
      ]> ∅)))
    )
  }

  /- Definition of function [append]. -/
  def impl_append : function := {
    f_args := [
      ("l1", void*),
      ("l2", void*)
    ],
    f_local_vars := [
      ("end", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "end" <-{ PtrOp }
          LocInfoE loc_396 (use{PtrOp} (LocInfoE loc_397 ("l1"))) ;
        locinfo: loc_374 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_390 ;
        if{IntOp i32, none}: LocInfoE loc_390 ((LocInfoE loc_391 (use{PtrOp} (LocInfoE loc_393 (!{PtrOp} (LocInfoE loc_394 ("end")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_395 (NULL)))
        then
        locinfo: loc_382 ;
          Goto "#2"
        else
        locinfo: loc_375 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_382 ;
        LocInfoE loc_383 ("end") <-{ PtrOp }
          LocInfoE loc_384 (&(LocInfoE loc_385 ((LocInfoE loc_386 (!{PtrOp} (LocInfoE loc_388 (!{PtrOp} (LocInfoE loc_389 ("end")))))) at{struct_list} "tail"))) ;
        locinfo: loc_374 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_375 ;
        LocInfoE loc_377 (!{PtrOp} (LocInfoE loc_378 ("end"))) <-{ PtrOp }
          LocInfoE loc_379 (use{PtrOp} (LocInfoE loc_380 ("l2"))) ;
        Return (VOID)
      ]> ∅)))
    )
  }

  /- Definition of function [member]. -/
  def impl_member : function := {
    f_args := [
      ("p", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
      ("prev", void*),
      ("cur", void*),
      ("head", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "prev" <-{ PtrOp }
          LocInfoE loc_445 (use{PtrOp} (LocInfoE loc_446 ("p"))) ;
        locinfo: loc_403 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_439 ;
        if{IntOp i32, none}: LocInfoE loc_439 ((LocInfoE loc_440 (use{PtrOp} (LocInfoE loc_442 (!{PtrOp} (LocInfoE loc_443 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_444 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_404 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_433 (use{PtrOp} (LocInfoE loc_435 (!{PtrOp} (LocInfoE loc_436 ("prev"))))) ;
        "head" <-{ PtrOp }
          LocInfoE loc_427 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_427 (use{PtrOp} (LocInfoE loc_428 ((LocInfoE loc_429 (!{PtrOp} (LocInfoE loc_430 ("cur")))) at{struct_list} "head"))))) ;
        locinfo: loc_420 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_420 ((LocInfoE loc_421 (use{IntOp size_t} (LocInfoE loc_423 (!{PtrOp} (LocInfoE loc_424 ("head")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_425 (use{IntOp size_t} (LocInfoE loc_426 ("k")))))
        then
        locinfo: loc_417 ;
          Goto "#5"
        else
        locinfo: loc_410 ;
          Goto "#6"
      ]> (
      <[ "#3" :=
        locinfo: loc_404 ;
        Return (LocInfoE loc_405 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_405 (i2v 0 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_410 ;
        LocInfoE loc_411 ("prev") <-{ PtrOp }
          LocInfoE loc_412 (&(LocInfoE loc_413 ((LocInfoE loc_414 (!{PtrOp} (LocInfoE loc_415 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_403 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_417 ;
        Return (LocInfoE loc_418 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_418 (i2v 1 i32))))
      ]> (
      <[ "#6" :=
        locinfo: loc_410 ;
        Goto "#4"
      ]> ∅))))))
    )
  }

  /- Definition of function [rev_append]. -/
  def impl_rev_append : function := {
    f_args := [
      ("l1", void*),
      ("l2", void*)
    ],
    f_local_vars := [
      ("cur", void*),
      ("cur_tail", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_483 (use{PtrOp} (LocInfoE loc_484 ("l1"))) ;
        locinfo: loc_453 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_479 ;
        if{IntOp i32, none}: LocInfoE loc_479 ((LocInfoE loc_480 (use{PtrOp} (LocInfoE loc_481 ("cur")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_482 (NULL)))
        then
        locinfo: loc_455 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_455 ;
        LocInfoE loc_474 ("cur_tail") <-{ PtrOp }
          LocInfoE loc_475 (use{PtrOp} (LocInfoE loc_476 ((LocInfoE loc_477 (!{PtrOp} (LocInfoE loc_478 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_456 ;
        LocInfoE loc_467 ((LocInfoE loc_468 (!{PtrOp} (LocInfoE loc_469 ("cur")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_470 (use{PtrOp} (LocInfoE loc_472 (!{PtrOp} (LocInfoE loc_473 ("l2"))))) ;
        locinfo: loc_457 ;
        LocInfoE loc_463 (!{PtrOp} (LocInfoE loc_464 ("l2"))) <-{ PtrOp }
          LocInfoE loc_465 (use{PtrOp} (LocInfoE loc_466 ("cur"))) ;
        locinfo: loc_458 ;
        LocInfoE loc_459 ("cur") <-{ PtrOp }
          LocInfoE loc_460 (use{PtrOp} (LocInfoE loc_461 ("cur_tail"))) ;
        locinfo: loc_453 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.tutorial.t03_list.generated_code
