import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t11_tree_set.generated_code
/- Generated from [tutorial/t11_tree_set.c]. -/
section code
  def file_0 : String := "tutorial/t11_tree_set.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 41 2 41 24
  def loc_12 : location_info := LocationInfo file_0 41 9 41 23
  def loc_15 : location_info := LocationInfo file_0 50 2 50 50
  def loc_16 : location_info := LocationInfo file_0 51 2 51 30
  def loc_17 : location_info := LocationInfo file_0 52 2 52 18
  def loc_18 : location_info := LocationInfo file_0 53 2 53 31
  def loc_19 : location_info := LocationInfo file_0 54 2 54 14
  def loc_20 : location_info := LocationInfo file_0 54 9 54 13
  def loc_21 : location_info := LocationInfo file_0 54 9 54 13
  def loc_22 : location_info := LocationInfo file_0 53 2 53 13
  def loc_23 : location_info := LocationInfo file_0 53 2 53 6
  def loc_24 : location_info := LocationInfo file_0 53 2 53 6
  def loc_25 : location_info := LocationInfo file_0 53 16 53 30
  def loc_26 : location_info := LocationInfo file_0 52 2 52 11
  def loc_27 : location_info := LocationInfo file_0 52 2 52 6
  def loc_28 : location_info := LocationInfo file_0 52 2 52 6
  def loc_29 : location_info := LocationInfo file_0 52 14 52 17
  def loc_30 : location_info := LocationInfo file_0 52 14 52 17
  def loc_31 : location_info := LocationInfo file_0 51 2 51 12
  def loc_32 : location_info := LocationInfo file_0 51 2 51 6
  def loc_33 : location_info := LocationInfo file_0 51 2 51 6
  def loc_34 : location_info := LocationInfo file_0 51 15 51 29
  def loc_35 : location_info := LocationInfo file_0 50 22 50 49
  def loc_36 : location_info := LocationInfo file_0 50 22 50 28
  def loc_37 : location_info := LocationInfo file_0 50 22 50 28
  def loc_38 : location_info := LocationInfo file_0 50 29 50 48
  def loc_43 : location_info := LocationInfo file_0 64 2 64 50
  def loc_44 : location_info := LocationInfo file_0 65 2 65 20
  def loc_45 : location_info := LocationInfo file_0 66 2 66 18
  def loc_46 : location_info := LocationInfo file_0 67 2 67 22
  def loc_47 : location_info := LocationInfo file_0 68 2 68 14
  def loc_48 : location_info := LocationInfo file_0 68 9 68 13
  def loc_49 : location_info := LocationInfo file_0 68 9 68 13
  def loc_50 : location_info := LocationInfo file_0 67 2 67 13
  def loc_51 : location_info := LocationInfo file_0 67 2 67 6
  def loc_52 : location_info := LocationInfo file_0 67 2 67 6
  def loc_53 : location_info := LocationInfo file_0 67 16 67 21
  def loc_54 : location_info := LocationInfo file_0 67 16 67 21
  def loc_55 : location_info := LocationInfo file_0 66 2 66 11
  def loc_56 : location_info := LocationInfo file_0 66 2 66 6
  def loc_57 : location_info := LocationInfo file_0 66 2 66 6
  def loc_58 : location_info := LocationInfo file_0 66 14 66 17
  def loc_59 : location_info := LocationInfo file_0 66 14 66 17
  def loc_60 : location_info := LocationInfo file_0 65 2 65 12
  def loc_61 : location_info := LocationInfo file_0 65 2 65 6
  def loc_62 : location_info := LocationInfo file_0 65 2 65 6
  def loc_63 : location_info := LocationInfo file_0 65 15 65 19
  def loc_64 : location_info := LocationInfo file_0 65 15 65 19
  def loc_65 : location_info := LocationInfo file_0 64 22 64 49
  def loc_66 : location_info := LocationInfo file_0 64 22 64 28
  def loc_67 : location_info := LocationInfo file_0 64 22 64 28
  def loc_68 : location_info := LocationInfo file_0 64 29 64 48
  def loc_73 : location_info := LocationInfo file_0 76 2 80 3
  def loc_74 : location_info := LocationInfo file_0 76 26 80 3
  def loc_75 : location_info := LocationInfo file_0 77 4 77 29
  def loc_76 : location_info := LocationInfo file_0 78 4 78 30
  def loc_77 : location_info := LocationInfo file_0 79 4 79 35
  def loc_78 : location_info := LocationInfo file_0 79 4 79 9
  def loc_79 : location_info := LocationInfo file_0 79 4 79 9
  def loc_80 : location_info := LocationInfo file_0 79 10 79 29
  def loc_81 : location_info := LocationInfo file_0 79 31 79 33
  def loc_82 : location_info := LocationInfo file_0 79 31 79 33
  def loc_83 : location_info := LocationInfo file_0 79 32 79 33
  def loc_84 : location_info := LocationInfo file_0 79 32 79 33
  def loc_85 : location_info := LocationInfo file_0 78 4 78 13
  def loc_86 : location_info := LocationInfo file_0 78 4 78 13
  def loc_87 : location_info := LocationInfo file_0 78 14 78 28
  def loc_88 : location_info := LocationInfo file_0 78 15 78 28
  def loc_89 : location_info := LocationInfo file_0 78 16 78 20
  def loc_90 : location_info := LocationInfo file_0 78 16 78 20
  def loc_91 : location_info := LocationInfo file_0 78 18 78 19
  def loc_92 : location_info := LocationInfo file_0 78 18 78 19
  def loc_93 : location_info := LocationInfo file_0 77 4 77 13
  def loc_94 : location_info := LocationInfo file_0 77 4 77 13
  def loc_95 : location_info := LocationInfo file_0 77 14 77 27
  def loc_96 : location_info := LocationInfo file_0 77 15 77 27
  def loc_97 : location_info := LocationInfo file_0 77 16 77 20
  def loc_98 : location_info := LocationInfo file_0 77 16 77 20
  def loc_99 : location_info := LocationInfo file_0 77 18 77 19
  def loc_100 : location_info := LocationInfo file_0 77 18 77 19
  def loc_101 : location_info := LocationInfo file_0 76 2 80 3
  def loc_102 : location_info := LocationInfo file_0 76 5 76 25
  def loc_103 : location_info := LocationInfo file_0 76 5 76 7
  def loc_104 : location_info := LocationInfo file_0 76 5 76 7
  def loc_105 : location_info := LocationInfo file_0 76 6 76 7
  def loc_106 : location_info := LocationInfo file_0 76 6 76 7
  def loc_107 : location_info := LocationInfo file_0 76 11 76 25
  def loc_110 : location_info := LocationInfo file_0 89 2 89 36
  def loc_111 : location_info := LocationInfo file_0 90 2 90 30
  def loc_112 : location_info := LocationInfo file_0 91 2 91 56
  def loc_113 : location_info := LocationInfo file_0 92 2 92 39
  def loc_114 : location_info := LocationInfo file_0 92 9 92 38
  def loc_115 : location_info := LocationInfo file_0 92 9 92 19
  def loc_116 : location_info := LocationInfo file_0 92 9 92 19
  def loc_117 : location_info := LocationInfo file_0 92 20 92 34
  def loc_118 : location_info := LocationInfo file_0 92 21 92 34
  def loc_119 : location_info := LocationInfo file_0 92 22 92 26
  def loc_120 : location_info := LocationInfo file_0 92 22 92 26
  def loc_121 : location_info := LocationInfo file_0 92 24 92 25
  def loc_122 : location_info := LocationInfo file_0 92 24 92 25
  def loc_123 : location_info := LocationInfo file_0 92 36 92 37
  def loc_124 : location_info := LocationInfo file_0 92 36 92 37
  def loc_125 : location_info := LocationInfo file_0 91 20 91 56
  def loc_126 : location_info := LocationInfo file_0 91 27 91 55
  def loc_127 : location_info := LocationInfo file_0 91 27 91 37
  def loc_128 : location_info := LocationInfo file_0 91 27 91 37
  def loc_129 : location_info := LocationInfo file_0 91 38 91 51
  def loc_130 : location_info := LocationInfo file_0 91 39 91 51
  def loc_131 : location_info := LocationInfo file_0 91 40 91 44
  def loc_132 : location_info := LocationInfo file_0 91 40 91 44
  def loc_133 : location_info := LocationInfo file_0 91 42 91 43
  def loc_134 : location_info := LocationInfo file_0 91 42 91 43
  def loc_135 : location_info := LocationInfo file_0 91 53 91 54
  def loc_136 : location_info := LocationInfo file_0 91 53 91 54
  def loc_137 : location_info := LocationInfo file_0 91 2 91 56
  def loc_138 : location_info := LocationInfo file_0 91 5 91 18
  def loc_139 : location_info := LocationInfo file_0 91 5 91 6
  def loc_140 : location_info := LocationInfo file_0 91 5 91 6
  def loc_141 : location_info := LocationInfo file_0 91 9 91 18
  def loc_142 : location_info := LocationInfo file_0 91 9 91 18
  def loc_143 : location_info := LocationInfo file_0 91 9 91 13
  def loc_144 : location_info := LocationInfo file_0 91 9 91 13
  def loc_145 : location_info := LocationInfo file_0 91 11 91 12
  def loc_146 : location_info := LocationInfo file_0 91 11 91 12
  def loc_147 : location_info := LocationInfo file_0 90 21 90 30
  def loc_148 : location_info := LocationInfo file_0 90 28 90 29
  def loc_149 : location_info := LocationInfo file_0 90 2 90 30
  def loc_150 : location_info := LocationInfo file_0 90 5 90 19
  def loc_151 : location_info := LocationInfo file_0 90 5 90 14
  def loc_152 : location_info := LocationInfo file_0 90 5 90 14
  def loc_153 : location_info := LocationInfo file_0 90 5 90 9
  def loc_154 : location_info := LocationInfo file_0 90 5 90 9
  def loc_155 : location_info := LocationInfo file_0 90 7 90 8
  def loc_156 : location_info := LocationInfo file_0 90 7 90 8
  def loc_157 : location_info := LocationInfo file_0 90 18 90 19
  def loc_158 : location_info := LocationInfo file_0 90 18 90 19
  def loc_159 : location_info := LocationInfo file_0 89 27 89 36
  def loc_160 : location_info := LocationInfo file_0 89 34 89 35
  def loc_161 : location_info := LocationInfo file_0 89 2 89 36
  def loc_162 : location_info := LocationInfo file_0 89 5 89 25
  def loc_163 : location_info := LocationInfo file_0 89 5 89 7
  def loc_164 : location_info := LocationInfo file_0 89 5 89 7
  def loc_165 : location_info := LocationInfo file_0 89 6 89 7
  def loc_166 : location_info := LocationInfo file_0 89 6 89 7
  def loc_167 : location_info := LocationInfo file_0 89 11 89 25
  def loc_170 : location_info := LocationInfo file_0 101 2 101 20
  def loc_171 : location_info := LocationInfo file_0 107 2 114 3
  def loc_172 : location_info := LocationInfo file_0 115 2 115 11
  def loc_173 : location_info := LocationInfo file_0 115 9 115 10
  def loc_174 : location_info := LocationInfo file_0 107 31 114 3
  def loc_175 : location_info := LocationInfo file_0 108 4 108 34
  def loc_176 : location_info := LocationInfo file_0 109 4 113 5
  def loc_177 : location_info := LocationInfo file_0 109 23 111 5
  def loc_178 : location_info := LocationInfo file_0 110 6 110 28
  def loc_179 : location_info := LocationInfo file_0 110 6 110 9
  def loc_180 : location_info := LocationInfo file_0 110 12 110 27
  def loc_181 : location_info := LocationInfo file_0 110 13 110 27
  def loc_182 : location_info := LocationInfo file_0 110 14 110 20
  def loc_183 : location_info := LocationInfo file_0 110 14 110 20
  def loc_184 : location_info := LocationInfo file_0 110 16 110 19
  def loc_185 : location_info := LocationInfo file_0 110 16 110 19
  def loc_186 : location_info := LocationInfo file_0 111 11 113 5
  def loc_187 : location_info := LocationInfo file_0 112 6 112 29
  def loc_188 : location_info := LocationInfo file_0 112 6 112 9
  def loc_189 : location_info := LocationInfo file_0 112 12 112 28
  def loc_190 : location_info := LocationInfo file_0 112 13 112 28
  def loc_191 : location_info := LocationInfo file_0 112 14 112 20
  def loc_192 : location_info := LocationInfo file_0 112 14 112 20
  def loc_193 : location_info := LocationInfo file_0 112 16 112 19
  def loc_194 : location_info := LocationInfo file_0 112 16 112 19
  def loc_195 : location_info := LocationInfo file_0 109 7 109 22
  def loc_196 : location_info := LocationInfo file_0 109 7 109 8
  def loc_197 : location_info := LocationInfo file_0 109 7 109 8
  def loc_198 : location_info := LocationInfo file_0 109 11 109 22
  def loc_199 : location_info := LocationInfo file_0 109 11 109 22
  def loc_200 : location_info := LocationInfo file_0 109 11 109 17
  def loc_201 : location_info := LocationInfo file_0 109 11 109 17
  def loc_202 : location_info := LocationInfo file_0 109 13 109 16
  def loc_203 : location_info := LocationInfo file_0 109 13 109 16
  def loc_204 : location_info := LocationInfo file_0 108 25 108 34
  def loc_205 : location_info := LocationInfo file_0 108 32 108 33
  def loc_206 : location_info := LocationInfo file_0 108 4 108 34
  def loc_207 : location_info := LocationInfo file_0 108 7 108 23
  def loc_208 : location_info := LocationInfo file_0 108 7 108 18
  def loc_209 : location_info := LocationInfo file_0 108 7 108 18
  def loc_210 : location_info := LocationInfo file_0 108 7 108 13
  def loc_211 : location_info := LocationInfo file_0 108 7 108 13
  def loc_212 : location_info := LocationInfo file_0 108 9 108 12
  def loc_213 : location_info := LocationInfo file_0 108 9 108 12
  def loc_214 : location_info := LocationInfo file_0 108 22 108 23
  def loc_215 : location_info := LocationInfo file_0 108 22 108 23
  def loc_216 : location_info := LocationInfo file_0 107 8 107 30
  def loc_217 : location_info := LocationInfo file_0 107 8 107 12
  def loc_218 : location_info := LocationInfo file_0 107 8 107 12
  def loc_219 : location_info := LocationInfo file_0 107 9 107 12
  def loc_220 : location_info := LocationInfo file_0 107 9 107 12
  def loc_221 : location_info := LocationInfo file_0 107 16 107 30
  def loc_222 : location_info := LocationInfo file_0 101 16 101 19
  def loc_223 : location_info := LocationInfo file_0 101 17 101 19
  def loc_224 : location_info := LocationInfo file_0 101 18 101 19
  def loc_225 : location_info := LocationInfo file_0 101 18 101 19
  def loc_230 : location_info := LocationInfo file_0 124 2 134 3
  def loc_231 : location_info := LocationInfo file_0 124 27 126 3
  def loc_232 : location_info := LocationInfo file_0 125 4 125 49
  def loc_233 : location_info := LocationInfo file_0 125 4 125 6
  def loc_234 : location_info := LocationInfo file_0 125 5 125 6
  def loc_235 : location_info := LocationInfo file_0 125 5 125 6
  def loc_236 : location_info := LocationInfo file_0 125 9 125 48
  def loc_237 : location_info := LocationInfo file_0 125 9 125 13
  def loc_238 : location_info := LocationInfo file_0 125 9 125 13
  def loc_239 : location_info := LocationInfo file_0 125 14 125 28
  def loc_240 : location_info := LocationInfo file_0 125 30 125 31
  def loc_241 : location_info := LocationInfo file_0 125 30 125 31
  def loc_242 : location_info := LocationInfo file_0 125 33 125 47
  def loc_243 : location_info := LocationInfo file_0 126 9 134 3
  def loc_244 : location_info := LocationInfo file_0 127 4 133 5
  def loc_245 : location_info := LocationInfo file_0 127 23 129 5
  def loc_246 : location_info := LocationInfo file_0 128 6 128 13
  def loc_248 : location_info := LocationInfo file_0 129 11 133 5
  def loc_249 : location_info := LocationInfo file_0 129 29 131 5
  def loc_250 : location_info := LocationInfo file_0 130 6 130 35
  def loc_251 : location_info := LocationInfo file_0 130 6 130 16
  def loc_252 : location_info := LocationInfo file_0 130 6 130 16
  def loc_253 : location_info := LocationInfo file_0 130 17 130 30
  def loc_254 : location_info := LocationInfo file_0 130 18 130 30
  def loc_255 : location_info := LocationInfo file_0 130 19 130 23
  def loc_256 : location_info := LocationInfo file_0 130 19 130 23
  def loc_257 : location_info := LocationInfo file_0 130 21 130 22
  def loc_258 : location_info := LocationInfo file_0 130 21 130 22
  def loc_259 : location_info := LocationInfo file_0 130 32 130 33
  def loc_260 : location_info := LocationInfo file_0 130 32 130 33
  def loc_261 : location_info := LocationInfo file_0 131 11 133 5
  def loc_262 : location_info := LocationInfo file_0 132 6 132 36
  def loc_263 : location_info := LocationInfo file_0 132 6 132 16
  def loc_264 : location_info := LocationInfo file_0 132 6 132 16
  def loc_265 : location_info := LocationInfo file_0 132 17 132 31
  def loc_266 : location_info := LocationInfo file_0 132 18 132 31
  def loc_267 : location_info := LocationInfo file_0 132 19 132 23
  def loc_268 : location_info := LocationInfo file_0 132 19 132 23
  def loc_269 : location_info := LocationInfo file_0 132 21 132 22
  def loc_270 : location_info := LocationInfo file_0 132 21 132 22
  def loc_271 : location_info := LocationInfo file_0 132 33 132 34
  def loc_272 : location_info := LocationInfo file_0 132 33 132 34
  def loc_273 : location_info := LocationInfo file_0 129 14 129 27
  def loc_274 : location_info := LocationInfo file_0 129 14 129 15
  def loc_275 : location_info := LocationInfo file_0 129 14 129 15
  def loc_276 : location_info := LocationInfo file_0 129 18 129 27
  def loc_277 : location_info := LocationInfo file_0 129 18 129 27
  def loc_278 : location_info := LocationInfo file_0 129 18 129 22
  def loc_279 : location_info := LocationInfo file_0 129 18 129 22
  def loc_280 : location_info := LocationInfo file_0 129 20 129 21
  def loc_281 : location_info := LocationInfo file_0 129 20 129 21
  def loc_282 : location_info := LocationInfo file_0 127 7 127 21
  def loc_283 : location_info := LocationInfo file_0 127 7 127 16
  def loc_284 : location_info := LocationInfo file_0 127 7 127 16
  def loc_285 : location_info := LocationInfo file_0 127 7 127 11
  def loc_286 : location_info := LocationInfo file_0 127 7 127 11
  def loc_287 : location_info := LocationInfo file_0 127 9 127 10
  def loc_288 : location_info := LocationInfo file_0 127 9 127 10
  def loc_289 : location_info := LocationInfo file_0 127 20 127 21
  def loc_290 : location_info := LocationInfo file_0 127 20 127 21
  def loc_291 : location_info := LocationInfo file_0 124 5 124 25
  def loc_292 : location_info := LocationInfo file_0 124 5 124 7
  def loc_293 : location_info := LocationInfo file_0 124 5 124 7
  def loc_294 : location_info := LocationInfo file_0 124 6 124 7
  def loc_295 : location_info := LocationInfo file_0 124 6 124 7
  def loc_296 : location_info := LocationInfo file_0 124 11 124 25
  def loc_299 : location_info := LocationInfo file_0 143 2 143 20
  def loc_300 : location_info := LocationInfo file_0 148 2 155 3
  def loc_301 : location_info := LocationInfo file_0 157 2 157 49
  def loc_302 : location_info := LocationInfo file_0 157 2 157 6
  def loc_303 : location_info := LocationInfo file_0 157 3 157 6
  def loc_304 : location_info := LocationInfo file_0 157 3 157 6
  def loc_305 : location_info := LocationInfo file_0 157 9 157 48
  def loc_306 : location_info := LocationInfo file_0 157 9 157 13
  def loc_307 : location_info := LocationInfo file_0 157 9 157 13
  def loc_308 : location_info := LocationInfo file_0 157 14 157 28
  def loc_309 : location_info := LocationInfo file_0 157 30 157 31
  def loc_310 : location_info := LocationInfo file_0 157 30 157 31
  def loc_311 : location_info := LocationInfo file_0 157 33 157 47
  def loc_312 : location_info := LocationInfo file_0 148 31 155 3
  def loc_313 : location_info := LocationInfo file_0 149 4 149 32
  def loc_314 : location_info := LocationInfo file_0 150 4 154 5
  def loc_315 : location_info := LocationInfo file_0 150 23 152 5
  def loc_316 : location_info := LocationInfo file_0 151 6 151 28
  def loc_317 : location_info := LocationInfo file_0 151 6 151 9
  def loc_318 : location_info := LocationInfo file_0 151 12 151 27
  def loc_319 : location_info := LocationInfo file_0 151 13 151 27
  def loc_320 : location_info := LocationInfo file_0 151 14 151 20
  def loc_321 : location_info := LocationInfo file_0 151 14 151 20
  def loc_322 : location_info := LocationInfo file_0 151 16 151 19
  def loc_323 : location_info := LocationInfo file_0 151 16 151 19
  def loc_324 : location_info := LocationInfo file_0 152 11 154 5
  def loc_325 : location_info := LocationInfo file_0 153 6 153 29
  def loc_326 : location_info := LocationInfo file_0 153 6 153 9
  def loc_327 : location_info := LocationInfo file_0 153 12 153 28
  def loc_328 : location_info := LocationInfo file_0 153 13 153 28
  def loc_329 : location_info := LocationInfo file_0 153 14 153 20
  def loc_330 : location_info := LocationInfo file_0 153 14 153 20
  def loc_331 : location_info := LocationInfo file_0 153 16 153 19
  def loc_332 : location_info := LocationInfo file_0 153 16 153 19
  def loc_333 : location_info := LocationInfo file_0 150 7 150 22
  def loc_334 : location_info := LocationInfo file_0 150 7 150 8
  def loc_335 : location_info := LocationInfo file_0 150 7 150 8
  def loc_336 : location_info := LocationInfo file_0 150 11 150 22
  def loc_337 : location_info := LocationInfo file_0 150 11 150 22
  def loc_338 : location_info := LocationInfo file_0 150 11 150 17
  def loc_339 : location_info := LocationInfo file_0 150 11 150 17
  def loc_340 : location_info := LocationInfo file_0 150 13 150 16
  def loc_341 : location_info := LocationInfo file_0 150 13 150 16
  def loc_342 : location_info := LocationInfo file_0 149 25 149 32
  def loc_344 : location_info := LocationInfo file_0 149 4 149 32
  def loc_345 : location_info := LocationInfo file_0 149 7 149 23
  def loc_346 : location_info := LocationInfo file_0 149 7 149 18
  def loc_347 : location_info := LocationInfo file_0 149 7 149 18
  def loc_348 : location_info := LocationInfo file_0 149 7 149 13
  def loc_349 : location_info := LocationInfo file_0 149 7 149 13
  def loc_350 : location_info := LocationInfo file_0 149 9 149 12
  def loc_351 : location_info := LocationInfo file_0 149 9 149 12
  def loc_352 : location_info := LocationInfo file_0 149 22 149 23
  def loc_353 : location_info := LocationInfo file_0 149 22 149 23
  def loc_354 : location_info := LocationInfo file_0 148 8 148 30
  def loc_355 : location_info := LocationInfo file_0 148 8 148 12
  def loc_356 : location_info := LocationInfo file_0 148 8 148 12
  def loc_357 : location_info := LocationInfo file_0 148 9 148 12
  def loc_358 : location_info := LocationInfo file_0 148 9 148 12
  def loc_359 : location_info := LocationInfo file_0 148 16 148 30
  def loc_360 : location_info := LocationInfo file_0 143 16 143 19
  def loc_361 : location_info := LocationInfo file_0 143 17 143 19
  def loc_362 : location_info := LocationInfo file_0 143 18 143 19
  def loc_363 : location_info := LocationInfo file_0 143 18 143 19
  def loc_368 : location_info := LocationInfo file_0 169 2 171 3
  def loc_369 : location_info := LocationInfo file_0 172 2 172 34
  def loc_370 : location_info := LocationInfo file_0 172 9 172 33
  def loc_371 : location_info := LocationInfo file_0 172 9 172 17
  def loc_372 : location_info := LocationInfo file_0 172 9 172 17
  def loc_373 : location_info := LocationInfo file_0 172 18 172 32
  def loc_374 : location_info := LocationInfo file_0 172 19 172 32
  def loc_375 : location_info := LocationInfo file_0 172 20 172 24
  def loc_376 : location_info := LocationInfo file_0 172 20 172 24
  def loc_377 : location_info := LocationInfo file_0 172 22 172 23
  def loc_378 : location_info := LocationInfo file_0 172 22 172 23
  def loc_379 : location_info := LocationInfo file_0 169 36 171 3
  def loc_380 : location_info := LocationInfo file_0 170 4 170 21
  def loc_381 : location_info := LocationInfo file_0 170 11 170 20
  def loc_382 : location_info := LocationInfo file_0 170 11 170 20
  def loc_383 : location_info := LocationInfo file_0 170 11 170 15
  def loc_384 : location_info := LocationInfo file_0 170 11 170 15
  def loc_385 : location_info := LocationInfo file_0 170 13 170 14
  def loc_386 : location_info := LocationInfo file_0 170 13 170 14
  def loc_387 : location_info := LocationInfo file_0 169 2 171 3
  def loc_388 : location_info := LocationInfo file_0 169 5 169 34
  def loc_389 : location_info := LocationInfo file_0 169 5 169 16
  def loc_390 : location_info := LocationInfo file_0 169 5 169 16
  def loc_391 : location_info := LocationInfo file_0 169 5 169 9
  def loc_392 : location_info := LocationInfo file_0 169 5 169 9
  def loc_393 : location_info := LocationInfo file_0 169 7 169 8
  def loc_394 : location_info := LocationInfo file_0 169 7 169 8
  def loc_395 : location_info := LocationInfo file_0 169 20 169 34
  def loc_398 : location_info := LocationInfo file_0 183 2 183 13
  def loc_399 : location_info := LocationInfo file_0 184 2 184 11
  def loc_400 : location_info := LocationInfo file_0 185 2 187 3
  def loc_401 : location_info := LocationInfo file_0 189 2 203 3
  def loc_402 : location_info := LocationInfo file_0 189 21 199 3
  def loc_403 : location_info := LocationInfo file_0 190 4 198 5
  def loc_404 : location_info := LocationInfo file_0 190 36 194 5
  def loc_405 : location_info := LocationInfo file_0 191 6 191 32
  def loc_406 : location_info := LocationInfo file_0 192 6 192 29
  def loc_407 : location_info := LocationInfo file_0 193 6 193 20
  def loc_408 : location_info := LocationInfo file_0 193 6 193 15
  def loc_409 : location_info := LocationInfo file_0 193 6 193 10
  def loc_410 : location_info := LocationInfo file_0 193 6 193 10
  def loc_411 : location_info := LocationInfo file_0 193 8 193 9
  def loc_412 : location_info := LocationInfo file_0 193 8 193 9
  def loc_413 : location_info := LocationInfo file_0 193 18 193 19
  def loc_414 : location_info := LocationInfo file_0 193 18 193 19
  def loc_415 : location_info := LocationInfo file_0 192 6 192 12
  def loc_416 : location_info := LocationInfo file_0 192 6 192 12
  def loc_417 : location_info := LocationInfo file_0 192 13 192 24
  def loc_418 : location_info := LocationInfo file_0 192 14 192 24
  def loc_419 : location_info := LocationInfo file_0 192 14 192 18
  def loc_420 : location_info := LocationInfo file_0 192 14 192 18
  def loc_421 : location_info := LocationInfo file_0 192 16 192 17
  def loc_422 : location_info := LocationInfo file_0 192 16 192 17
  def loc_423 : location_info := LocationInfo file_0 192 26 192 27
  def loc_424 : location_info := LocationInfo file_0 192 26 192 27
  def loc_425 : location_info := LocationInfo file_0 191 6 191 7
  def loc_426 : location_info := LocationInfo file_0 191 10 191 31
  def loc_427 : location_info := LocationInfo file_0 191 10 191 18
  def loc_428 : location_info := LocationInfo file_0 191 10 191 18
  def loc_429 : location_info := LocationInfo file_0 191 19 191 30
  def loc_430 : location_info := LocationInfo file_0 191 20 191 30
  def loc_431 : location_info := LocationInfo file_0 191 20 191 24
  def loc_432 : location_info := LocationInfo file_0 191 20 191 24
  def loc_433 : location_info := LocationInfo file_0 191 22 191 23
  def loc_434 : location_info := LocationInfo file_0 191 22 191 23
  def loc_435 : location_info := LocationInfo file_0 194 11 198 5
  def loc_436 : location_info := LocationInfo file_0 195 6 195 24
  def loc_437 : location_info := LocationInfo file_0 196 6 196 37
  def loc_438 : location_info := LocationInfo file_0 197 6 197 15
  def loc_439 : location_info := LocationInfo file_0 197 6 197 8
  def loc_440 : location_info := LocationInfo file_0 197 7 197 8
  def loc_441 : location_info := LocationInfo file_0 197 7 197 8
  def loc_442 : location_info := LocationInfo file_0 197 11 197 14
  def loc_443 : location_info := LocationInfo file_0 197 11 197 14
  def loc_444 : location_info := LocationInfo file_0 196 6 196 11
  def loc_445 : location_info := LocationInfo file_0 196 6 196 11
  def loc_446 : location_info := LocationInfo file_0 196 12 196 31
  def loc_447 : location_info := LocationInfo file_0 196 33 196 35
  def loc_448 : location_info := LocationInfo file_0 196 33 196 35
  def loc_449 : location_info := LocationInfo file_0 196 34 196 35
  def loc_450 : location_info := LocationInfo file_0 196 34 196 35
  def loc_451 : location_info := LocationInfo file_0 195 6 195 9
  def loc_452 : location_info := LocationInfo file_0 195 12 195 23
  def loc_453 : location_info := LocationInfo file_0 195 12 195 23
  def loc_454 : location_info := LocationInfo file_0 195 12 195 16
  def loc_455 : location_info := LocationInfo file_0 195 12 195 16
  def loc_456 : location_info := LocationInfo file_0 195 14 195 15
  def loc_457 : location_info := LocationInfo file_0 195 14 195 15
  def loc_458 : location_info := LocationInfo file_0 190 7 190 35
  def loc_459 : location_info := LocationInfo file_0 190 7 190 17
  def loc_460 : location_info := LocationInfo file_0 190 7 190 17
  def loc_461 : location_info := LocationInfo file_0 190 7 190 11
  def loc_462 : location_info := LocationInfo file_0 190 7 190 11
  def loc_463 : location_info := LocationInfo file_0 190 9 190 10
  def loc_464 : location_info := LocationInfo file_0 190 9 190 10
  def loc_465 : location_info := LocationInfo file_0 190 21 190 35
  def loc_466 : location_info := LocationInfo file_0 199 9 203 3
  def loc_467 : location_info := LocationInfo file_0 199 26 201 3
  def loc_468 : location_info := LocationInfo file_0 200 4 200 27
  def loc_469 : location_info := LocationInfo file_0 200 4 200 10
  def loc_470 : location_info := LocationInfo file_0 200 4 200 10
  def loc_471 : location_info := LocationInfo file_0 200 11 200 22
  def loc_472 : location_info := LocationInfo file_0 200 12 200 22
  def loc_473 : location_info := LocationInfo file_0 200 12 200 16
  def loc_474 : location_info := LocationInfo file_0 200 12 200 16
  def loc_475 : location_info := LocationInfo file_0 200 14 200 15
  def loc_476 : location_info := LocationInfo file_0 200 14 200 15
  def loc_477 : location_info := LocationInfo file_0 200 24 200 25
  def loc_478 : location_info := LocationInfo file_0 200 24 200 25
  def loc_479 : location_info := LocationInfo file_0 201 9 203 3
  def loc_480 : location_info := LocationInfo file_0 202 4 202 28
  def loc_481 : location_info := LocationInfo file_0 202 4 202 10
  def loc_482 : location_info := LocationInfo file_0 202 4 202 10
  def loc_483 : location_info := LocationInfo file_0 202 11 202 23
  def loc_484 : location_info := LocationInfo file_0 202 12 202 23
  def loc_485 : location_info := LocationInfo file_0 202 12 202 16
  def loc_486 : location_info := LocationInfo file_0 202 12 202 16
  def loc_487 : location_info := LocationInfo file_0 202 14 202 15
  def loc_488 : location_info := LocationInfo file_0 202 14 202 15
  def loc_489 : location_info := LocationInfo file_0 202 25 202 26
  def loc_490 : location_info := LocationInfo file_0 202 25 202 26
  def loc_491 : location_info := LocationInfo file_0 199 12 199 25
  def loc_492 : location_info := LocationInfo file_0 199 12 199 13
  def loc_493 : location_info := LocationInfo file_0 199 12 199 13
  def loc_494 : location_info := LocationInfo file_0 199 16 199 25
  def loc_495 : location_info := LocationInfo file_0 199 16 199 25
  def loc_496 : location_info := LocationInfo file_0 199 16 199 20
  def loc_497 : location_info := LocationInfo file_0 199 16 199 20
  def loc_498 : location_info := LocationInfo file_0 199 18 199 19
  def loc_499 : location_info := LocationInfo file_0 199 18 199 19
  def loc_500 : location_info := LocationInfo file_0 189 5 189 19
  def loc_501 : location_info := LocationInfo file_0 189 5 189 6
  def loc_502 : location_info := LocationInfo file_0 189 5 189 6
  def loc_503 : location_info := LocationInfo file_0 189 10 189 19
  def loc_504 : location_info := LocationInfo file_0 189 10 189 19
  def loc_505 : location_info := LocationInfo file_0 189 10 189 14
  def loc_506 : location_info := LocationInfo file_0 189 10 189 14
  def loc_507 : location_info := LocationInfo file_0 189 12 189 13
  def loc_508 : location_info := LocationInfo file_0 189 12 189 13
  def loc_509 : location_info := LocationInfo file_0 185 27 187 3
  def loc_510 : location_info := LocationInfo file_0 186 4 186 11
  def loc_512 : location_info := LocationInfo file_0 185 2 187 3
  def loc_513 : location_info := LocationInfo file_0 185 5 185 25
  def loc_514 : location_info := LocationInfo file_0 185 5 185 7
  def loc_515 : location_info := LocationInfo file_0 185 5 185 7
  def loc_516 : location_info := LocationInfo file_0 185 6 185 7
  def loc_517 : location_info := LocationInfo file_0 185 6 185 7
  def loc_518 : location_info := LocationInfo file_0 185 11 185 25
  def loc_521 : location_info := LocationInfo file_0 209 2 209 21
  def loc_522 : location_info := LocationInfo file_0 210 2 210 14
  def loc_523 : location_info := LocationInfo file_0 214 2 214 16
  def loc_524 : location_info := LocationInfo file_0 216 2 216 24
  def loc_525 : location_info := LocationInfo file_0 217 2 217 24
  def loc_526 : location_info := LocationInfo file_0 219 2 219 16
  def loc_527 : location_info := LocationInfo file_0 222 2 222 16
  def loc_528 : location_info := LocationInfo file_0 223 2 223 24
  def loc_529 : location_info := LocationInfo file_0 225 2 225 16
  def loc_530 : location_info := LocationInfo file_0 228 2 228 16
  def loc_531 : location_info := LocationInfo file_0 230 2 230 11
  def loc_532 : location_info := LocationInfo file_0 230 9 230 10
  def loc_533 : location_info := LocationInfo file_0 228 2 228 11
  def loc_534 : location_info := LocationInfo file_0 228 2 228 11
  def loc_535 : location_info := LocationInfo file_0 228 12 228 14
  def loc_536 : location_info := LocationInfo file_0 228 13 228 14
  def loc_537 : location_info := LocationInfo file_0 225 2 225 8
  def loc_538 : location_info := LocationInfo file_0 225 2 225 8
  def loc_539 : location_info := LocationInfo file_0 225 9 225 11
  def loc_540 : location_info := LocationInfo file_0 225 10 225 11
  def loc_541 : location_info := LocationInfo file_0 225 13 225 14
  def loc_542 : location_info := LocationInfo file_0 223 9 223 22
  def loc_543 : location_info := LocationInfo file_0 223 9 223 15
  def loc_544 : location_info := LocationInfo file_0 223 9 223 15
  def loc_545 : location_info := LocationInfo file_0 223 16 223 18
  def loc_546 : location_info := LocationInfo file_0 223 17 223 18
  def loc_547 : location_info := LocationInfo file_0 223 20 223 21
  def loc_548 : location_info := LocationInfo file_0 222 2 222 8
  def loc_549 : location_info := LocationInfo file_0 222 2 222 8
  def loc_550 : location_info := LocationInfo file_0 222 9 222 11
  def loc_551 : location_info := LocationInfo file_0 222 10 222 11
  def loc_552 : location_info := LocationInfo file_0 222 13 222 14
  def loc_553 : location_info := LocationInfo file_0 219 2 219 8
  def loc_554 : location_info := LocationInfo file_0 219 2 219 8
  def loc_555 : location_info := LocationInfo file_0 219 9 219 11
  def loc_556 : location_info := LocationInfo file_0 219 10 219 11
  def loc_557 : location_info := LocationInfo file_0 219 13 219 14
  def loc_558 : location_info := LocationInfo file_0 217 9 217 22
  def loc_559 : location_info := LocationInfo file_0 217 9 217 15
  def loc_560 : location_info := LocationInfo file_0 217 9 217 15
  def loc_561 : location_info := LocationInfo file_0 217 16 217 18
  def loc_562 : location_info := LocationInfo file_0 217 17 217 18
  def loc_563 : location_info := LocationInfo file_0 217 20 217 21
  def loc_564 : location_info := LocationInfo file_0 216 9 216 22
  def loc_565 : location_info := LocationInfo file_0 216 9 216 15
  def loc_566 : location_info := LocationInfo file_0 216 9 216 15
  def loc_567 : location_info := LocationInfo file_0 216 16 216 18
  def loc_568 : location_info := LocationInfo file_0 216 17 216 18
  def loc_569 : location_info := LocationInfo file_0 216 20 216 21
  def loc_570 : location_info := LocationInfo file_0 214 2 214 8
  def loc_571 : location_info := LocationInfo file_0 214 2 214 8
  def loc_572 : location_info := LocationInfo file_0 214 9 214 11
  def loc_573 : location_info := LocationInfo file_0 214 10 214 11
  def loc_574 : location_info := LocationInfo file_0 214 13 214 14
  def loc_575 : location_info := LocationInfo file_0 210 2 210 3
  def loc_576 : location_info := LocationInfo file_0 210 6 210 13
  def loc_577 : location_info := LocationInfo file_0 210 6 210 10
  def loc_578 : location_info := LocationInfo file_0 210 6 210 10
  def loc_579 : location_info := LocationInfo file_0 210 11 210 12
  def loc_580 : location_info := LocationInfo file_0 209 13 209 20
  def loc_581 : location_info := LocationInfo file_0 209 13 209 18
  def loc_582 : location_info := LocationInfo file_0 209 13 209 18

  /- Definition of struct [__cerbty_unnamed_tag_37]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_37 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [tree]. -/
  def struct_tree : struct_layout := {
    sl_members := [
      (some "left", void*),
      (some "right", void*),
      (some "key", it_layout size_t)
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

  /- Definition of function [empty]. -/
  def impl_empty : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (NULL))
      ]> ∅
    )
  }

  /- Definition of function [init]. -/
  def impl_init (global_talloc : loc): function := {
    f_args := [
      ("key", it_layout size_t)
    ],
    f_local_vars := [
      ("node", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "node" <-{ PtrOp }
          LocInfoE loc_35 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_35 (Call (LocInfoE loc_37 (global_talloc)) [ LocInfoE loc_38 (i2v (layout_of struct_tree).ly_size size_t) ]))) ;
        locinfo: loc_16 ;
        LocInfoE loc_31 ((LocInfoE loc_32 (!{PtrOp} (LocInfoE loc_33 ("node")))) at{struct_tree} "left") <-{ PtrOp }
          LocInfoE loc_34 (NULL) ;
        locinfo: loc_17 ;
        LocInfoE loc_26 ((LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("node")))) at{struct_tree} "key") <-{ IntOp size_t }
          LocInfoE loc_29 (use{IntOp size_t} (LocInfoE loc_30 ("key"))) ;
        locinfo: loc_18 ;
        LocInfoE loc_22 ((LocInfoE loc_23 (!{PtrOp} (LocInfoE loc_24 ("node")))) at{struct_tree} "right") <-{ PtrOp }
          LocInfoE loc_25 (NULL) ;
        locinfo: loc_19 ;
        Return (LocInfoE loc_20 (use{PtrOp} (LocInfoE loc_21 ("node"))))
      ]> ∅
    )
  }

  /- Definition of function [node]. -/
  def impl_node (global_talloc : loc): function := {
    f_args := [
      ("left", void*),
      ("key", it_layout size_t),
      ("right", void*)
    ],
    f_local_vars := [
      ("node", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "node" <-{ PtrOp }
          LocInfoE loc_65 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_65 (Call (LocInfoE loc_67 (global_talloc)) [ LocInfoE loc_68 (i2v (layout_of struct_tree).ly_size size_t) ]))) ;
        locinfo: loc_44 ;
        LocInfoE loc_60 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("node")))) at{struct_tree} "left") <-{ PtrOp }
          LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("left"))) ;
        locinfo: loc_45 ;
        LocInfoE loc_55 ((LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("node")))) at{struct_tree} "key") <-{ IntOp size_t }
          LocInfoE loc_58 (use{IntOp size_t} (LocInfoE loc_59 ("key"))) ;
        locinfo: loc_46 ;
        LocInfoE loc_50 ((LocInfoE loc_51 (!{PtrOp} (LocInfoE loc_52 ("node")))) at{struct_tree} "right") <-{ PtrOp }
          LocInfoE loc_53 (use{PtrOp} (LocInfoE loc_54 ("right"))) ;
        locinfo: loc_47 ;
        Return (LocInfoE loc_48 (use{PtrOp} (LocInfoE loc_49 ("node"))))
      ]> ∅
    )
  }

  /- Definition of function [free_tree]. -/
  def impl_free_tree (global_free_tree global_tfree : loc): function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_102 ;
        if{IntOp i32, none}: LocInfoE loc_102 ((LocInfoE loc_103 (use{PtrOp} (LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("t")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_107 (NULL)))
        then
        locinfo: loc_75 ;
          Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_75 ;
        expr: (LocInfoE loc_75 (Call (LocInfoE loc_94 (global_free_tree)) [ LocInfoE loc_95 (&(LocInfoE loc_96 ((LocInfoE loc_97 (!{PtrOp} (LocInfoE loc_99 (!{PtrOp} (LocInfoE loc_100 ("t")))))) at{struct_tree} "left"))) ])) ;
        locinfo: loc_76 ;
        expr: (LocInfoE loc_76 (Call (LocInfoE loc_86 (global_free_tree)) [ LocInfoE loc_87 (&(LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_91 (!{PtrOp} (LocInfoE loc_92 ("t")))))) at{struct_tree} "right"))) ])) ;
        locinfo: loc_77 ;
        expr: (LocInfoE loc_77 (Call (LocInfoE loc_79 (global_tfree)) [ LocInfoE loc_80 (i2v (layout_of struct_tree).ly_size size_t) ,
        LocInfoE loc_81 (use{PtrOp} (LocInfoE loc_83 (!{PtrOp} (LocInfoE loc_84 ("t"))))) ])) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [member_rec]. -/
  def impl_member_rec (global_member_rec : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_162 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_162 ((LocInfoE loc_163 (use{PtrOp} (LocInfoE loc_165 (!{PtrOp} (LocInfoE loc_166 ("t")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_167 (NULL)))
        then
        locinfo: loc_159 ;
          Goto "#8"
        else
        locinfo: loc_150 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_150 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_150 ((LocInfoE loc_151 (use{IntOp size_t} (LocInfoE loc_152 ((LocInfoE loc_153 (!{PtrOp} (LocInfoE loc_155 (!{PtrOp} (LocInfoE loc_156 ("t")))))) at{struct_tree} "key")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_157 (use{IntOp size_t} (LocInfoE loc_158 ("k")))))
        then
        locinfo: loc_147 ;
          Goto "#6"
        else
        locinfo: loc_138 ;
          Goto "#7"
      ]> (
      <[ "#2" :=
        locinfo: loc_138 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_138 ((LocInfoE loc_139 (use{IntOp size_t} (LocInfoE loc_140 ("k")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_141 (use{IntOp size_t} (LocInfoE loc_142 ((LocInfoE loc_143 (!{PtrOp} (LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_125 ;
          Goto "#4"
        else
        locinfo: loc_113 ;
          Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_113 ;
        Return (LocInfoE loc_114 (Call (LocInfoE loc_116 (global_member_rec)) [ LocInfoE loc_117 (&(LocInfoE loc_118 ((LocInfoE loc_119 (!{PtrOp} (LocInfoE loc_121 (!{PtrOp} (LocInfoE loc_122 ("t")))))) at{struct_tree} "right"))) ,
               LocInfoE loc_123 (use{IntOp size_t} (LocInfoE loc_124 ("k"))) ]))
      ]> (
      <[ "#4" :=
        locinfo: loc_125 ;
        Return (LocInfoE loc_126 (Call (LocInfoE loc_128 (global_member_rec)) [ LocInfoE loc_129 (&(LocInfoE loc_130 ((LocInfoE loc_131 (!{PtrOp} (LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("t")))))) at{struct_tree} "left"))) ,
               LocInfoE loc_135 (use{IntOp size_t} (LocInfoE loc_136 ("k"))) ]))
      ]> (
      <[ "#5" :=
        locinfo: loc_113 ;
        Goto "#3"
      ]> (
      <[ "#6" :=
        locinfo: loc_147 ;
        Return (LocInfoE loc_148 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_148 (i2v 1 i32))))
      ]> (
      <[ "#7" :=
        locinfo: loc_138 ;
        Goto "#2"
      ]> (
      <[ "#8" :=
        locinfo: loc_159 ;
        Return (LocInfoE loc_160 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_160 (i2v 0 i32))))
      ]> (
      <[ "#9" :=
        locinfo: loc_150 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [member]. -/
  def impl_member : function := {
    f_args := [
      ("t", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
      ("cur", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_222 (&(LocInfoE loc_224 (!{PtrOp} (LocInfoE loc_225 ("t"))))) ;
        locinfo: loc_171 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_216 ;
        if{IntOp i32, none}: LocInfoE loc_216 ((LocInfoE loc_217 (use{PtrOp} (LocInfoE loc_219 (!{PtrOp} (LocInfoE loc_220 ("cur")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_221 (NULL)))
        then
        locinfo: loc_207 ;
          Goto "#2"
        else
        locinfo: loc_172 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_207 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_207 ((LocInfoE loc_208 (use{IntOp size_t} (LocInfoE loc_209 ((LocInfoE loc_210 (!{PtrOp} (LocInfoE loc_212 (!{PtrOp} (LocInfoE loc_213 ("cur")))))) at{struct_tree} "key")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_214 (use{IntOp size_t} (LocInfoE loc_215 ("k")))))
        then
        locinfo: loc_204 ;
          Goto "#7"
        else
        locinfo: loc_195 ;
          Goto "#8"
      ]> (
      <[ "#3" :=
        locinfo: loc_172 ;
        Return (LocInfoE loc_173 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_173 (i2v 0 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_195 ;
        if{IntOp i32, none}: LocInfoE loc_195 ((LocInfoE loc_196 (use{IntOp size_t} (LocInfoE loc_197 ("k")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_198 (use{IntOp size_t} (LocInfoE loc_199 ((LocInfoE loc_200 (!{PtrOp} (LocInfoE loc_202 (!{PtrOp} (LocInfoE loc_203 ("cur")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_178 ;
          Goto "#5"
        else
        locinfo: loc_187 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_178 ;
        LocInfoE loc_179 ("cur") <-{ PtrOp }
          LocInfoE loc_180 (&(LocInfoE loc_181 ((LocInfoE loc_182 (!{PtrOp} (LocInfoE loc_184 (!{PtrOp} (LocInfoE loc_185 ("cur")))))) at{struct_tree} "left"))) ;
        locinfo: loc_171 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_187 ;
        LocInfoE loc_188 ("cur") <-{ PtrOp }
          LocInfoE loc_189 (&(LocInfoE loc_190 ((LocInfoE loc_191 (!{PtrOp} (LocInfoE loc_193 (!{PtrOp} (LocInfoE loc_194 ("cur")))))) at{struct_tree} "right"))) ;
        locinfo: loc_171 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_204 ;
        Return (LocInfoE loc_205 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_205 (i2v 1 i32))))
      ]> (
      <[ "#8" :=
        locinfo: loc_195 ;
        Goto "#4"
      ]> ∅))))))))
    )
  }

  /- Definition of function [insert_rec]. -/
  def impl_insert_rec (global_insert_rec global_node : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_291 ;
        if{IntOp i32, none}: LocInfoE loc_291 ((LocInfoE loc_292 (use{PtrOp} (LocInfoE loc_294 (!{PtrOp} (LocInfoE loc_295 ("t")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_296 (NULL)))
        then
        locinfo: loc_232 ;
          Goto "#1"
        else
        locinfo: loc_282 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_232 ;
        LocInfoE loc_234 (!{PtrOp} (LocInfoE loc_235 ("t"))) <-{ PtrOp }
          LocInfoE loc_236 (Call (LocInfoE loc_238 (global_node)) [ LocInfoE loc_239 (NULL) ,
          LocInfoE loc_240 (use{IntOp size_t} (LocInfoE loc_241 ("k"))) ,
          LocInfoE loc_242 (NULL) ]) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_282 ;
        if{IntOp i32, none}: LocInfoE loc_282 ((LocInfoE loc_283 (use{IntOp size_t} (LocInfoE loc_284 ((LocInfoE loc_285 (!{PtrOp} (LocInfoE loc_287 (!{PtrOp} (LocInfoE loc_288 ("t")))))) at{struct_tree} "key")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_289 (use{IntOp size_t} (LocInfoE loc_290 ("k")))))
        then
        locinfo: loc_246 ;
          Goto "#3"
        else
        locinfo: loc_273 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_246 ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_273 ;
        if{IntOp i32, none}: LocInfoE loc_273 ((LocInfoE loc_274 (use{IntOp size_t} (LocInfoE loc_275 ("k")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_276 (use{IntOp size_t} (LocInfoE loc_277 ((LocInfoE loc_278 (!{PtrOp} (LocInfoE loc_280 (!{PtrOp} (LocInfoE loc_281 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_250 ;
          Goto "#5"
        else
        locinfo: loc_262 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_250 ;
        expr: (LocInfoE loc_250 (Call (LocInfoE loc_252 (global_insert_rec)) [ LocInfoE loc_253 (&(LocInfoE loc_254 ((LocInfoE loc_255 (!{PtrOp} (LocInfoE loc_257 (!{PtrOp} (LocInfoE loc_258 ("t")))))) at{struct_tree} "left"))) ,
        LocInfoE loc_259 (use{IntOp size_t} (LocInfoE loc_260 ("k"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#6" :=
        locinfo: loc_262 ;
        expr: (LocInfoE loc_262 (Call (LocInfoE loc_264 (global_insert_rec)) [ LocInfoE loc_265 (&(LocInfoE loc_266 ((LocInfoE loc_267 (!{PtrOp} (LocInfoE loc_269 (!{PtrOp} (LocInfoE loc_270 ("t")))))) at{struct_tree} "right"))) ,
        LocInfoE loc_271 (use{IntOp size_t} (LocInfoE loc_272 ("k"))) ])) ;
        Return (VOID)
      ]> ∅))))))
    )
  }

  /- Definition of function [insert]. -/
  def impl_insert (global_node : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
      ("cur", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_360 (&(LocInfoE loc_362 (!{PtrOp} (LocInfoE loc_363 ("t"))))) ;
        locinfo: loc_300 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_354 ;
        if{IntOp i32, none}: LocInfoE loc_354 ((LocInfoE loc_355 (use{PtrOp} (LocInfoE loc_357 (!{PtrOp} (LocInfoE loc_358 ("cur")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_359 (NULL)))
        then
        locinfo: loc_345 ;
          Goto "#2"
        else
        locinfo: loc_301 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_345 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_345 ((LocInfoE loc_346 (use{IntOp size_t} (LocInfoE loc_347 ((LocInfoE loc_348 (!{PtrOp} (LocInfoE loc_350 (!{PtrOp} (LocInfoE loc_351 ("cur")))))) at{struct_tree} "key")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_352 (use{IntOp size_t} (LocInfoE loc_353 ("k")))))
        then
        locinfo: loc_342 ;
          Goto "#7"
        else
        locinfo: loc_333 ;
          Goto "#8"
      ]> (
      <[ "#3" :=
        locinfo: loc_301 ;
        LocInfoE loc_303 (!{PtrOp} (LocInfoE loc_304 ("cur"))) <-{ PtrOp }
          LocInfoE loc_305 (Call (LocInfoE loc_307 (global_node)) [ LocInfoE loc_308 (NULL) ,
          LocInfoE loc_309 (use{IntOp size_t} (LocInfoE loc_310 ("k"))) ,
          LocInfoE loc_311 (NULL) ]) ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_333 ;
        if{IntOp i32, none}: LocInfoE loc_333 ((LocInfoE loc_334 (use{IntOp size_t} (LocInfoE loc_335 ("k")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_336 (use{IntOp size_t} (LocInfoE loc_337 ((LocInfoE loc_338 (!{PtrOp} (LocInfoE loc_340 (!{PtrOp} (LocInfoE loc_341 ("cur")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_316 ;
          Goto "#5"
        else
        locinfo: loc_325 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_316 ;
        LocInfoE loc_317 ("cur") <-{ PtrOp }
          LocInfoE loc_318 (&(LocInfoE loc_319 ((LocInfoE loc_320 (!{PtrOp} (LocInfoE loc_322 (!{PtrOp} (LocInfoE loc_323 ("cur")))))) at{struct_tree} "left"))) ;
        locinfo: loc_300 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_325 ;
        LocInfoE loc_326 ("cur") <-{ PtrOp }
          LocInfoE loc_327 (&(LocInfoE loc_328 ((LocInfoE loc_329 (!{PtrOp} (LocInfoE loc_331 (!{PtrOp} (LocInfoE loc_332 ("cur")))))) at{struct_tree} "right"))) ;
        locinfo: loc_300 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_342 ;
        Return (VOID)
      ]> (
      <[ "#8" :=
        locinfo: loc_333 ;
        Goto "#4"
      ]> ∅))))))))
    )
  }

  /- Definition of function [tree_max]. -/
  def impl_tree_max (global_tree_max : loc): function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_388 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_388 ((LocInfoE loc_389 (use{PtrOp} (LocInfoE loc_390 ((LocInfoE loc_391 (!{PtrOp} (LocInfoE loc_393 (!{PtrOp} (LocInfoE loc_394 ("t")))))) at{struct_tree} "right")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_395 (NULL)))
        then
        locinfo: loc_380 ;
          Goto "#2"
        else
        locinfo: loc_369 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_369 ;
        Return (LocInfoE loc_370 (Call (LocInfoE loc_372 (global_tree_max)) [ LocInfoE loc_373 (&(LocInfoE loc_374 ((LocInfoE loc_375 (!{PtrOp} (LocInfoE loc_377 (!{PtrOp} (LocInfoE loc_378 ("t")))))) at{struct_tree} "right"))) ]))
      ]> (
      <[ "#2" :=
        locinfo: loc_380 ;
        Return (LocInfoE loc_381 (use{IntOp size_t} (LocInfoE loc_382 ((LocInfoE loc_383 (!{PtrOp} (LocInfoE loc_385 (!{PtrOp} (LocInfoE loc_386 ("t")))))) at{struct_tree} "key"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_369 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [remove]. -/
  def impl_remove (global_remove global_tfree global_tree_max : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
      ("m", it_layout size_t),
      ("tmp", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_513 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_513 ((LocInfoE loc_514 (use{PtrOp} (LocInfoE loc_516 (!{PtrOp} (LocInfoE loc_517 ("t")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_518 (NULL)))
        then
        locinfo: loc_510 ;
          Goto "#8"
        else
        locinfo: loc_500 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_500 ;
        if{IntOp i32, none}: LocInfoE loc_500 ((LocInfoE loc_501 (use{IntOp size_t} (LocInfoE loc_502 ("k")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_503 (use{IntOp size_t} (LocInfoE loc_504 ((LocInfoE loc_505 (!{PtrOp} (LocInfoE loc_507 (!{PtrOp} (LocInfoE loc_508 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_458 ;
          Goto "#2"
        else
        locinfo: loc_491 ;
          Goto "#5"
      ]> (
      <[ "#2" :=
        locinfo: loc_458 ;
        if{IntOp i32, none}: LocInfoE loc_458 ((LocInfoE loc_459 (use{PtrOp} (LocInfoE loc_460 ((LocInfoE loc_461 (!{PtrOp} (LocInfoE loc_463 (!{PtrOp} (LocInfoE loc_464 ("t")))))) at{struct_tree} "left")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_465 (NULL)))
        then
        locinfo: loc_405 ;
          Goto "#3"
        else
        locinfo: loc_436 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_405 ;
        LocInfoE loc_425 ("m") <-{ IntOp size_t }
          LocInfoE loc_426 (Call (LocInfoE loc_428 (global_tree_max)) [ LocInfoE loc_429 (&(LocInfoE loc_430 ((LocInfoE loc_431 (!{PtrOp} (LocInfoE loc_433 (!{PtrOp} (LocInfoE loc_434 ("t")))))) at{struct_tree} "left"))) ]) ;
        locinfo: loc_406 ;
        expr: (LocInfoE loc_406 (Call (LocInfoE loc_416 (global_remove)) [ LocInfoE loc_417 (&(LocInfoE loc_418 ((LocInfoE loc_419 (!{PtrOp} (LocInfoE loc_421 (!{PtrOp} (LocInfoE loc_422 ("t")))))) at{struct_tree} "left"))) ,
        LocInfoE loc_423 (use{IntOp size_t} (LocInfoE loc_424 ("m"))) ])) ;
        locinfo: loc_407 ;
        LocInfoE loc_408 ((LocInfoE loc_409 (!{PtrOp} (LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("t")))))) at{struct_tree} "key") <-{ IntOp size_t }
          LocInfoE loc_413 (use{IntOp size_t} (LocInfoE loc_414 ("m"))) ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_436 ;
        LocInfoE loc_451 ("tmp") <-{ PtrOp }
          LocInfoE loc_452 (use{PtrOp} (LocInfoE loc_453 ((LocInfoE loc_454 (!{PtrOp} (LocInfoE loc_456 (!{PtrOp} (LocInfoE loc_457 ("t")))))) at{struct_tree} "right"))) ;
        locinfo: loc_437 ;
        expr: (LocInfoE loc_437 (Call (LocInfoE loc_445 (global_tfree)) [ LocInfoE loc_446 (i2v (layout_of struct_tree).ly_size size_t) ,
        LocInfoE loc_447 (use{PtrOp} (LocInfoE loc_449 (!{PtrOp} (LocInfoE loc_450 ("t"))))) ])) ;
        locinfo: loc_438 ;
        LocInfoE loc_440 (!{PtrOp} (LocInfoE loc_441 ("t"))) <-{ PtrOp }
          LocInfoE loc_442 (use{PtrOp} (LocInfoE loc_443 ("tmp"))) ;
        Return (VOID)
      ]> (
      <[ "#5" :=
        locinfo: loc_491 ;
        if{IntOp i32, none}: LocInfoE loc_491 ((LocInfoE loc_492 (use{IntOp size_t} (LocInfoE loc_493 ("k")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_494 (use{IntOp size_t} (LocInfoE loc_495 ((LocInfoE loc_496 (!{PtrOp} (LocInfoE loc_498 (!{PtrOp} (LocInfoE loc_499 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_468 ;
          Goto "#6"
        else
        locinfo: loc_480 ;
          Goto "#7"
      ]> (
      <[ "#6" :=
        locinfo: loc_468 ;
        expr: (LocInfoE loc_468 (Call (LocInfoE loc_470 (global_remove)) [ LocInfoE loc_471 (&(LocInfoE loc_472 ((LocInfoE loc_473 (!{PtrOp} (LocInfoE loc_475 (!{PtrOp} (LocInfoE loc_476 ("t")))))) at{struct_tree} "left"))) ,
        LocInfoE loc_477 (use{IntOp size_t} (LocInfoE loc_478 ("k"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#7" :=
        locinfo: loc_480 ;
        expr: (LocInfoE loc_480 (Call (LocInfoE loc_482 (global_remove)) [ LocInfoE loc_483 (&(LocInfoE loc_484 ((LocInfoE loc_485 (!{PtrOp} (LocInfoE loc_487 (!{PtrOp} (LocInfoE loc_488 ("t")))))) at{struct_tree} "right"))) ,
        LocInfoE loc_489 (use{IntOp size_t} (LocInfoE loc_490 ("k"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#8" :=
        locinfo: loc_510 ;
        Return (VOID)
      ]> (
      <[ "#9" :=
        locinfo: loc_500 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [main]. -/
  def impl_main (global_empty global_free_tree global_init global_insert global_member global_remove : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("t", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "t" <-{ PtrOp }
          LocInfoE loc_580 (Call (LocInfoE loc_582 (global_empty)) [  ]) ;
        locinfo: loc_522 ;
        LocInfoE loc_575 ("t") <-{ PtrOp }
          LocInfoE loc_576 (Call (LocInfoE loc_578 (global_init)) [ LocInfoE loc_579 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_579 (i2v 3 i32))) ]) ;
        locinfo: loc_523 ;
        expr: (LocInfoE loc_523 (Call (LocInfoE loc_571 (global_insert)) [ LocInfoE loc_572 (&(LocInfoE loc_573 ("t"))) ,
        LocInfoE loc_574 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_574 (i2v 2 i32))) ])) ;
        locinfo: loc_524 ;
        assert{BoolOp}: (LocInfoE loc_564 (Call (LocInfoE loc_566 (global_member)) [ LocInfoE loc_567 (&(LocInfoE loc_568 ("t"))) ,
        LocInfoE loc_569 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_569 (i2v 2 i32))) ])) ;
        locinfo: loc_525 ;
        assert{BoolOp}: (LocInfoE loc_558 (Call (LocInfoE loc_560 (global_member)) [ LocInfoE loc_561 (&(LocInfoE loc_562 ("t"))) ,
        LocInfoE loc_563 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_563 (i2v 3 i32))) ])) ;
        locinfo: loc_526 ;
        expr: (LocInfoE loc_526 (Call (LocInfoE loc_554 (global_remove)) [ LocInfoE loc_555 (&(LocInfoE loc_556 ("t"))) ,
        LocInfoE loc_557 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_557 (i2v 3 i32))) ])) ;
        locinfo: loc_527 ;
        expr: (LocInfoE loc_527 (Call (LocInfoE loc_549 (global_insert)) [ LocInfoE loc_550 (&(LocInfoE loc_551 ("t"))) ,
        LocInfoE loc_552 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_552 (i2v 3 i32))) ])) ;
        locinfo: loc_528 ;
        assert{BoolOp}: (LocInfoE loc_542 (Call (LocInfoE loc_544 (global_member)) [ LocInfoE loc_545 (&(LocInfoE loc_546 ("t"))) ,
        LocInfoE loc_547 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_547 (i2v 2 i32))) ])) ;
        locinfo: loc_529 ;
        expr: (LocInfoE loc_529 (Call (LocInfoE loc_538 (global_remove)) [ LocInfoE loc_539 (&(LocInfoE loc_540 ("t"))) ,
        LocInfoE loc_541 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_541 (i2v 3 i32))) ])) ;
        locinfo: loc_530 ;
        expr: (LocInfoE loc_530 (Call (LocInfoE loc_534 (global_free_tree)) [ LocInfoE loc_535 (&(LocInfoE loc_536 ("t"))) ])) ;
        locinfo: loc_531 ;
        Return (LocInfoE loc_532 (i2v 0 i32))
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t11_tree_set.generated_code
