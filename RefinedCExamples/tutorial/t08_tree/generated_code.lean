import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t08_tree.generated_code
/- Generated from [tutorial/t08_tree.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t08_tree.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 39 2 39 24
  def loc_12 : location_info := LocationInfo file_1 39 9 39 23
  def loc_15 : location_info := LocationInfo file_1 47 2 47 50
  def loc_16 : location_info := LocationInfo file_1 48 2 48 30
  def loc_17 : location_info := LocationInfo file_1 49 2 49 18
  def loc_18 : location_info := LocationInfo file_1 50 2 50 31
  def loc_19 : location_info := LocationInfo file_1 51 2 51 14
  def loc_20 : location_info := LocationInfo file_1 51 9 51 13
  def loc_21 : location_info := LocationInfo file_1 51 9 51 13
  def loc_22 : location_info := LocationInfo file_1 50 2 50 13
  def loc_23 : location_info := LocationInfo file_1 50 2 50 6
  def loc_24 : location_info := LocationInfo file_1 50 2 50 6
  def loc_25 : location_info := LocationInfo file_1 50 16 50 30
  def loc_26 : location_info := LocationInfo file_1 49 2 49 11
  def loc_27 : location_info := LocationInfo file_1 49 2 49 6
  def loc_28 : location_info := LocationInfo file_1 49 2 49 6
  def loc_29 : location_info := LocationInfo file_1 49 14 49 17
  def loc_30 : location_info := LocationInfo file_1 49 14 49 17
  def loc_31 : location_info := LocationInfo file_1 48 2 48 12
  def loc_32 : location_info := LocationInfo file_1 48 2 48 6
  def loc_33 : location_info := LocationInfo file_1 48 2 48 6
  def loc_34 : location_info := LocationInfo file_1 48 15 48 29
  def loc_35 : location_info := LocationInfo file_1 47 22 47 49
  def loc_36 : location_info := LocationInfo file_1 47 22 47 28
  def loc_37 : location_info := LocationInfo file_1 47 22 47 28
  def loc_38 : location_info := LocationInfo file_1 47 29 47 48
  def loc_43 : location_info := LocationInfo file_1 59 2 59 50
  def loc_44 : location_info := LocationInfo file_1 60 2 60 20
  def loc_45 : location_info := LocationInfo file_1 61 2 61 18
  def loc_46 : location_info := LocationInfo file_1 62 2 62 22
  def loc_47 : location_info := LocationInfo file_1 63 2 63 14
  def loc_48 : location_info := LocationInfo file_1 63 9 63 13
  def loc_49 : location_info := LocationInfo file_1 63 9 63 13
  def loc_50 : location_info := LocationInfo file_1 62 2 62 13
  def loc_51 : location_info := LocationInfo file_1 62 2 62 6
  def loc_52 : location_info := LocationInfo file_1 62 2 62 6
  def loc_53 : location_info := LocationInfo file_1 62 16 62 21
  def loc_54 : location_info := LocationInfo file_1 62 16 62 21
  def loc_55 : location_info := LocationInfo file_1 61 2 61 11
  def loc_56 : location_info := LocationInfo file_1 61 2 61 6
  def loc_57 : location_info := LocationInfo file_1 61 2 61 6
  def loc_58 : location_info := LocationInfo file_1 61 14 61 17
  def loc_59 : location_info := LocationInfo file_1 61 14 61 17
  def loc_60 : location_info := LocationInfo file_1 60 2 60 12
  def loc_61 : location_info := LocationInfo file_1 60 2 60 6
  def loc_62 : location_info := LocationInfo file_1 60 2 60 6
  def loc_63 : location_info := LocationInfo file_1 60 15 60 19
  def loc_64 : location_info := LocationInfo file_1 60 15 60 19
  def loc_65 : location_info := LocationInfo file_1 59 22 59 49
  def loc_66 : location_info := LocationInfo file_1 59 22 59 28
  def loc_67 : location_info := LocationInfo file_1 59 22 59 28
  def loc_68 : location_info := LocationInfo file_1 59 29 59 48
  def loc_73 : location_info := LocationInfo file_1 71 2 75 3
  def loc_74 : location_info := LocationInfo file_1 71 26 75 3
  def loc_75 : location_info := LocationInfo file_1 72 4 72 29
  def loc_76 : location_info := LocationInfo file_1 73 4 73 30
  def loc_77 : location_info := LocationInfo file_1 74 4 74 35
  def loc_78 : location_info := LocationInfo file_1 74 4 74 9
  def loc_79 : location_info := LocationInfo file_1 74 4 74 9
  def loc_80 : location_info := LocationInfo file_1 74 10 74 29
  def loc_81 : location_info := LocationInfo file_1 74 31 74 33
  def loc_82 : location_info := LocationInfo file_1 74 31 74 33
  def loc_83 : location_info := LocationInfo file_1 74 32 74 33
  def loc_84 : location_info := LocationInfo file_1 74 32 74 33
  def loc_85 : location_info := LocationInfo file_1 73 4 73 13
  def loc_86 : location_info := LocationInfo file_1 73 4 73 13
  def loc_87 : location_info := LocationInfo file_1 73 14 73 28
  def loc_88 : location_info := LocationInfo file_1 73 15 73 28
  def loc_89 : location_info := LocationInfo file_1 73 16 73 20
  def loc_90 : location_info := LocationInfo file_1 73 16 73 20
  def loc_91 : location_info := LocationInfo file_1 73 18 73 19
  def loc_92 : location_info := LocationInfo file_1 73 18 73 19
  def loc_93 : location_info := LocationInfo file_1 72 4 72 13
  def loc_94 : location_info := LocationInfo file_1 72 4 72 13
  def loc_95 : location_info := LocationInfo file_1 72 14 72 27
  def loc_96 : location_info := LocationInfo file_1 72 15 72 27
  def loc_97 : location_info := LocationInfo file_1 72 16 72 20
  def loc_98 : location_info := LocationInfo file_1 72 16 72 20
  def loc_99 : location_info := LocationInfo file_1 72 18 72 19
  def loc_100 : location_info := LocationInfo file_1 72 18 72 19
  def loc_101 : location_info := LocationInfo file_1 71 2 75 3
  def loc_102 : location_info := LocationInfo file_1 71 5 71 25
  def loc_103 : location_info := LocationInfo file_1 71 5 71 7
  def loc_104 : location_info := LocationInfo file_1 71 5 71 7
  def loc_105 : location_info := LocationInfo file_1 71 6 71 7
  def loc_106 : location_info := LocationInfo file_1 71 6 71 7
  def loc_107 : location_info := LocationInfo file_1 71 11 71 25
  def loc_110 : location_info := LocationInfo file_1 84 2 84 36
  def loc_111 : location_info := LocationInfo file_1 85 2 85 30
  def loc_112 : location_info := LocationInfo file_1 86 2 86 56
  def loc_113 : location_info := LocationInfo file_1 87 2 87 39
  def loc_114 : location_info := LocationInfo file_1 87 9 87 38
  def loc_115 : location_info := LocationInfo file_1 87 9 87 19
  def loc_116 : location_info := LocationInfo file_1 87 9 87 19
  def loc_117 : location_info := LocationInfo file_1 87 20 87 34
  def loc_118 : location_info := LocationInfo file_1 87 21 87 34
  def loc_119 : location_info := LocationInfo file_1 87 22 87 26
  def loc_120 : location_info := LocationInfo file_1 87 22 87 26
  def loc_121 : location_info := LocationInfo file_1 87 24 87 25
  def loc_122 : location_info := LocationInfo file_1 87 24 87 25
  def loc_123 : location_info := LocationInfo file_1 87 36 87 37
  def loc_124 : location_info := LocationInfo file_1 87 36 87 37
  def loc_125 : location_info := LocationInfo file_1 86 20 86 56
  def loc_126 : location_info := LocationInfo file_1 86 27 86 55
  def loc_127 : location_info := LocationInfo file_1 86 27 86 37
  def loc_128 : location_info := LocationInfo file_1 86 27 86 37
  def loc_129 : location_info := LocationInfo file_1 86 38 86 51
  def loc_130 : location_info := LocationInfo file_1 86 39 86 51
  def loc_131 : location_info := LocationInfo file_1 86 40 86 44
  def loc_132 : location_info := LocationInfo file_1 86 40 86 44
  def loc_133 : location_info := LocationInfo file_1 86 42 86 43
  def loc_134 : location_info := LocationInfo file_1 86 42 86 43
  def loc_135 : location_info := LocationInfo file_1 86 53 86 54
  def loc_136 : location_info := LocationInfo file_1 86 53 86 54
  def loc_137 : location_info := LocationInfo file_1 86 2 86 56
  def loc_138 : location_info := LocationInfo file_1 86 5 86 18
  def loc_139 : location_info := LocationInfo file_1 86 5 86 6
  def loc_140 : location_info := LocationInfo file_1 86 5 86 6
  def loc_141 : location_info := LocationInfo file_1 86 9 86 18
  def loc_142 : location_info := LocationInfo file_1 86 9 86 18
  def loc_143 : location_info := LocationInfo file_1 86 9 86 13
  def loc_144 : location_info := LocationInfo file_1 86 9 86 13
  def loc_145 : location_info := LocationInfo file_1 86 11 86 12
  def loc_146 : location_info := LocationInfo file_1 86 11 86 12
  def loc_147 : location_info := LocationInfo file_1 85 21 85 30
  def loc_148 : location_info := LocationInfo file_1 85 28 85 29
  def loc_149 : location_info := LocationInfo file_1 85 2 85 30
  def loc_150 : location_info := LocationInfo file_1 85 5 85 19
  def loc_151 : location_info := LocationInfo file_1 85 5 85 14
  def loc_152 : location_info := LocationInfo file_1 85 5 85 14
  def loc_153 : location_info := LocationInfo file_1 85 5 85 9
  def loc_154 : location_info := LocationInfo file_1 85 5 85 9
  def loc_155 : location_info := LocationInfo file_1 85 7 85 8
  def loc_156 : location_info := LocationInfo file_1 85 7 85 8
  def loc_157 : location_info := LocationInfo file_1 85 18 85 19
  def loc_158 : location_info := LocationInfo file_1 85 18 85 19
  def loc_159 : location_info := LocationInfo file_1 84 27 84 36
  def loc_160 : location_info := LocationInfo file_1 84 34 84 35
  def loc_161 : location_info := LocationInfo file_1 84 2 84 36
  def loc_162 : location_info := LocationInfo file_1 84 5 84 25
  def loc_163 : location_info := LocationInfo file_1 84 5 84 7
  def loc_164 : location_info := LocationInfo file_1 84 5 84 7
  def loc_165 : location_info := LocationInfo file_1 84 6 84 7
  def loc_166 : location_info := LocationInfo file_1 84 6 84 7
  def loc_167 : location_info := LocationInfo file_1 84 11 84 25
  def loc_170 : location_info := LocationInfo file_1 96 2 96 20
  def loc_171 : location_info := LocationInfo file_1 102 2 109 3
  def loc_172 : location_info := LocationInfo file_1 110 2 110 11
  def loc_173 : location_info := LocationInfo file_1 110 9 110 10
  def loc_174 : location_info := LocationInfo file_1 102 31 109 3
  def loc_175 : location_info := LocationInfo file_1 103 4 103 34
  def loc_176 : location_info := LocationInfo file_1 104 4 108 5
  def loc_177 : location_info := LocationInfo file_1 104 23 106 5
  def loc_178 : location_info := LocationInfo file_1 105 6 105 28
  def loc_179 : location_info := LocationInfo file_1 105 6 105 9
  def loc_180 : location_info := LocationInfo file_1 105 12 105 27
  def loc_181 : location_info := LocationInfo file_1 105 13 105 27
  def loc_182 : location_info := LocationInfo file_1 105 14 105 20
  def loc_183 : location_info := LocationInfo file_1 105 14 105 20
  def loc_184 : location_info := LocationInfo file_1 105 16 105 19
  def loc_185 : location_info := LocationInfo file_1 105 16 105 19
  def loc_186 : location_info := LocationInfo file_1 106 11 108 5
  def loc_187 : location_info := LocationInfo file_1 107 6 107 29
  def loc_188 : location_info := LocationInfo file_1 107 6 107 9
  def loc_189 : location_info := LocationInfo file_1 107 12 107 28
  def loc_190 : location_info := LocationInfo file_1 107 13 107 28
  def loc_191 : location_info := LocationInfo file_1 107 14 107 20
  def loc_192 : location_info := LocationInfo file_1 107 14 107 20
  def loc_193 : location_info := LocationInfo file_1 107 16 107 19
  def loc_194 : location_info := LocationInfo file_1 107 16 107 19
  def loc_195 : location_info := LocationInfo file_1 104 7 104 22
  def loc_196 : location_info := LocationInfo file_1 104 7 104 8
  def loc_197 : location_info := LocationInfo file_1 104 7 104 8
  def loc_198 : location_info := LocationInfo file_1 104 11 104 22
  def loc_199 : location_info := LocationInfo file_1 104 11 104 22
  def loc_200 : location_info := LocationInfo file_1 104 11 104 17
  def loc_201 : location_info := LocationInfo file_1 104 11 104 17
  def loc_202 : location_info := LocationInfo file_1 104 13 104 16
  def loc_203 : location_info := LocationInfo file_1 104 13 104 16
  def loc_204 : location_info := LocationInfo file_1 103 25 103 34
  def loc_205 : location_info := LocationInfo file_1 103 32 103 33
  def loc_206 : location_info := LocationInfo file_1 103 4 103 34
  def loc_207 : location_info := LocationInfo file_1 103 7 103 23
  def loc_208 : location_info := LocationInfo file_1 103 7 103 18
  def loc_209 : location_info := LocationInfo file_1 103 7 103 18
  def loc_210 : location_info := LocationInfo file_1 103 7 103 13
  def loc_211 : location_info := LocationInfo file_1 103 7 103 13
  def loc_212 : location_info := LocationInfo file_1 103 9 103 12
  def loc_213 : location_info := LocationInfo file_1 103 9 103 12
  def loc_214 : location_info := LocationInfo file_1 103 22 103 23
  def loc_215 : location_info := LocationInfo file_1 103 22 103 23
  def loc_216 : location_info := LocationInfo file_1 102 8 102 30
  def loc_217 : location_info := LocationInfo file_1 102 8 102 12
  def loc_218 : location_info := LocationInfo file_1 102 8 102 12
  def loc_219 : location_info := LocationInfo file_1 102 9 102 12
  def loc_220 : location_info := LocationInfo file_1 102 9 102 12
  def loc_221 : location_info := LocationInfo file_1 102 16 102 30
  def loc_222 : location_info := LocationInfo file_1 96 16 96 19
  def loc_223 : location_info := LocationInfo file_1 96 17 96 19
  def loc_224 : location_info := LocationInfo file_1 96 18 96 19
  def loc_225 : location_info := LocationInfo file_1 96 18 96 19
  def loc_230 : location_info := LocationInfo file_1 118 2 127 3
  def loc_231 : location_info := LocationInfo file_1 118 26 120 3
  def loc_232 : location_info := LocationInfo file_1 119 4 119 49
  def loc_233 : location_info := LocationInfo file_1 119 4 119 6
  def loc_234 : location_info := LocationInfo file_1 119 5 119 6
  def loc_235 : location_info := LocationInfo file_1 119 5 119 6
  def loc_236 : location_info := LocationInfo file_1 119 9 119 48
  def loc_237 : location_info := LocationInfo file_1 119 9 119 13
  def loc_238 : location_info := LocationInfo file_1 119 9 119 13
  def loc_239 : location_info := LocationInfo file_1 119 14 119 28
  def loc_240 : location_info := LocationInfo file_1 119 30 119 31
  def loc_241 : location_info := LocationInfo file_1 119 30 119 31
  def loc_242 : location_info := LocationInfo file_1 119 33 119 47
  def loc_243 : location_info := LocationInfo file_1 120 9 127 3
  def loc_244 : location_info := LocationInfo file_1 121 4 121 30
  def loc_245 : location_info := LocationInfo file_1 122 4 126 5
  def loc_246 : location_info := LocationInfo file_1 122 21 124 5
  def loc_247 : location_info := LocationInfo file_1 123 6 123 35
  def loc_248 : location_info := LocationInfo file_1 123 6 123 16
  def loc_249 : location_info := LocationInfo file_1 123 6 123 16
  def loc_250 : location_info := LocationInfo file_1 123 17 123 30
  def loc_251 : location_info := LocationInfo file_1 123 18 123 30
  def loc_252 : location_info := LocationInfo file_1 123 19 123 23
  def loc_253 : location_info := LocationInfo file_1 123 19 123 23
  def loc_254 : location_info := LocationInfo file_1 123 21 123 22
  def loc_255 : location_info := LocationInfo file_1 123 21 123 22
  def loc_256 : location_info := LocationInfo file_1 123 32 123 33
  def loc_257 : location_info := LocationInfo file_1 123 32 123 33
  def loc_258 : location_info := LocationInfo file_1 124 11 126 5
  def loc_259 : location_info := LocationInfo file_1 125 6 125 36
  def loc_260 : location_info := LocationInfo file_1 125 6 125 16
  def loc_261 : location_info := LocationInfo file_1 125 6 125 16
  def loc_262 : location_info := LocationInfo file_1 125 17 125 31
  def loc_263 : location_info := LocationInfo file_1 125 18 125 31
  def loc_264 : location_info := LocationInfo file_1 125 19 125 23
  def loc_265 : location_info := LocationInfo file_1 125 19 125 23
  def loc_266 : location_info := LocationInfo file_1 125 21 125 22
  def loc_267 : location_info := LocationInfo file_1 125 21 125 22
  def loc_268 : location_info := LocationInfo file_1 125 33 125 34
  def loc_269 : location_info := LocationInfo file_1 125 33 125 34
  def loc_270 : location_info := LocationInfo file_1 122 7 122 20
  def loc_271 : location_info := LocationInfo file_1 122 7 122 8
  def loc_272 : location_info := LocationInfo file_1 122 7 122 8
  def loc_273 : location_info := LocationInfo file_1 122 11 122 20
  def loc_274 : location_info := LocationInfo file_1 122 11 122 20
  def loc_275 : location_info := LocationInfo file_1 122 11 122 15
  def loc_276 : location_info := LocationInfo file_1 122 11 122 15
  def loc_277 : location_info := LocationInfo file_1 122 13 122 14
  def loc_278 : location_info := LocationInfo file_1 122 13 122 14
  def loc_279 : location_info := LocationInfo file_1 121 23 121 30
  def loc_281 : location_info := LocationInfo file_1 121 4 121 30
  def loc_282 : location_info := LocationInfo file_1 121 7 121 21
  def loc_283 : location_info := LocationInfo file_1 121 7 121 16
  def loc_284 : location_info := LocationInfo file_1 121 7 121 16
  def loc_285 : location_info := LocationInfo file_1 121 7 121 11
  def loc_286 : location_info := LocationInfo file_1 121 7 121 11
  def loc_287 : location_info := LocationInfo file_1 121 9 121 10
  def loc_288 : location_info := LocationInfo file_1 121 9 121 10
  def loc_289 : location_info := LocationInfo file_1 121 20 121 21
  def loc_290 : location_info := LocationInfo file_1 121 20 121 21
  def loc_291 : location_info := LocationInfo file_1 118 5 118 25
  def loc_292 : location_info := LocationInfo file_1 118 5 118 7
  def loc_293 : location_info := LocationInfo file_1 118 5 118 7
  def loc_294 : location_info := LocationInfo file_1 118 6 118 7
  def loc_295 : location_info := LocationInfo file_1 118 6 118 7
  def loc_296 : location_info := LocationInfo file_1 118 11 118 25
  def loc_299 : location_info := LocationInfo file_1 135 2 135 20
  def loc_300 : location_info := LocationInfo file_1 140 2 147 3
  def loc_301 : location_info := LocationInfo file_1 149 2 149 49
  def loc_302 : location_info := LocationInfo file_1 149 2 149 6
  def loc_303 : location_info := LocationInfo file_1 149 3 149 6
  def loc_304 : location_info := LocationInfo file_1 149 3 149 6
  def loc_305 : location_info := LocationInfo file_1 149 9 149 48
  def loc_306 : location_info := LocationInfo file_1 149 9 149 13
  def loc_307 : location_info := LocationInfo file_1 149 9 149 13
  def loc_308 : location_info := LocationInfo file_1 149 14 149 28
  def loc_309 : location_info := LocationInfo file_1 149 30 149 31
  def loc_310 : location_info := LocationInfo file_1 149 30 149 31
  def loc_311 : location_info := LocationInfo file_1 149 33 149 47
  def loc_312 : location_info := LocationInfo file_1 140 31 147 3
  def loc_313 : location_info := LocationInfo file_1 141 4 141 32
  def loc_314 : location_info := LocationInfo file_1 142 4 146 5
  def loc_315 : location_info := LocationInfo file_1 142 23 144 5
  def loc_316 : location_info := LocationInfo file_1 143 6 143 28
  def loc_317 : location_info := LocationInfo file_1 143 6 143 9
  def loc_318 : location_info := LocationInfo file_1 143 12 143 27
  def loc_319 : location_info := LocationInfo file_1 143 13 143 27
  def loc_320 : location_info := LocationInfo file_1 143 14 143 20
  def loc_321 : location_info := LocationInfo file_1 143 14 143 20
  def loc_322 : location_info := LocationInfo file_1 143 16 143 19
  def loc_323 : location_info := LocationInfo file_1 143 16 143 19
  def loc_324 : location_info := LocationInfo file_1 144 11 146 5
  def loc_325 : location_info := LocationInfo file_1 145 6 145 29
  def loc_326 : location_info := LocationInfo file_1 145 6 145 9
  def loc_327 : location_info := LocationInfo file_1 145 12 145 28
  def loc_328 : location_info := LocationInfo file_1 145 13 145 28
  def loc_329 : location_info := LocationInfo file_1 145 14 145 20
  def loc_330 : location_info := LocationInfo file_1 145 14 145 20
  def loc_331 : location_info := LocationInfo file_1 145 16 145 19
  def loc_332 : location_info := LocationInfo file_1 145 16 145 19
  def loc_333 : location_info := LocationInfo file_1 142 7 142 22
  def loc_334 : location_info := LocationInfo file_1 142 7 142 8
  def loc_335 : location_info := LocationInfo file_1 142 7 142 8
  def loc_336 : location_info := LocationInfo file_1 142 11 142 22
  def loc_337 : location_info := LocationInfo file_1 142 11 142 22
  def loc_338 : location_info := LocationInfo file_1 142 11 142 17
  def loc_339 : location_info := LocationInfo file_1 142 11 142 17
  def loc_340 : location_info := LocationInfo file_1 142 13 142 16
  def loc_341 : location_info := LocationInfo file_1 142 13 142 16
  def loc_342 : location_info := LocationInfo file_1 141 25 141 32
  def loc_344 : location_info := LocationInfo file_1 141 4 141 32
  def loc_345 : location_info := LocationInfo file_1 141 7 141 23
  def loc_346 : location_info := LocationInfo file_1 141 7 141 18
  def loc_347 : location_info := LocationInfo file_1 141 7 141 18
  def loc_348 : location_info := LocationInfo file_1 141 7 141 13
  def loc_349 : location_info := LocationInfo file_1 141 7 141 13
  def loc_350 : location_info := LocationInfo file_1 141 9 141 12
  def loc_351 : location_info := LocationInfo file_1 141 9 141 12
  def loc_352 : location_info := LocationInfo file_1 141 22 141 23
  def loc_353 : location_info := LocationInfo file_1 141 22 141 23
  def loc_354 : location_info := LocationInfo file_1 140 8 140 30
  def loc_355 : location_info := LocationInfo file_1 140 8 140 12
  def loc_356 : location_info := LocationInfo file_1 140 8 140 12
  def loc_357 : location_info := LocationInfo file_1 140 9 140 12
  def loc_358 : location_info := LocationInfo file_1 140 9 140 12
  def loc_359 : location_info := LocationInfo file_1 140 16 140 30
  def loc_360 : location_info := LocationInfo file_1 135 16 135 19
  def loc_361 : location_info := LocationInfo file_1 135 17 135 19
  def loc_362 : location_info := LocationInfo file_1 135 18 135 19
  def loc_363 : location_info := LocationInfo file_1 135 18 135 19
  def loc_368 : location_info := LocationInfo file_1 159 4 161 5
  def loc_369 : location_info := LocationInfo file_1 162 4 162 36
  def loc_370 : location_info := LocationInfo file_1 162 11 162 35
  def loc_371 : location_info := LocationInfo file_1 162 11 162 19
  def loc_372 : location_info := LocationInfo file_1 162 11 162 19
  def loc_373 : location_info := LocationInfo file_1 162 20 162 34
  def loc_374 : location_info := LocationInfo file_1 162 21 162 34
  def loc_375 : location_info := LocationInfo file_1 162 22 162 26
  def loc_376 : location_info := LocationInfo file_1 162 22 162 26
  def loc_377 : location_info := LocationInfo file_1 162 24 162 25
  def loc_378 : location_info := LocationInfo file_1 162 24 162 25
  def loc_379 : location_info := LocationInfo file_1 159 38 161 5
  def loc_380 : location_info := LocationInfo file_1 160 8 160 25
  def loc_381 : location_info := LocationInfo file_1 160 15 160 24
  def loc_382 : location_info := LocationInfo file_1 160 15 160 24
  def loc_383 : location_info := LocationInfo file_1 160 15 160 19
  def loc_384 : location_info := LocationInfo file_1 160 15 160 19
  def loc_385 : location_info := LocationInfo file_1 160 17 160 18
  def loc_386 : location_info := LocationInfo file_1 160 17 160 18
  def loc_387 : location_info := LocationInfo file_1 159 4 161 5
  def loc_388 : location_info := LocationInfo file_1 159 7 159 36
  def loc_389 : location_info := LocationInfo file_1 159 7 159 18
  def loc_390 : location_info := LocationInfo file_1 159 7 159 18
  def loc_391 : location_info := LocationInfo file_1 159 7 159 11
  def loc_392 : location_info := LocationInfo file_1 159 7 159 11
  def loc_393 : location_info := LocationInfo file_1 159 9 159 10
  def loc_394 : location_info := LocationInfo file_1 159 9 159 10
  def loc_395 : location_info := LocationInfo file_1 159 22 159 36
  def loc_398 : location_info := LocationInfo file_1 170 2 170 13
  def loc_399 : location_info := LocationInfo file_1 171 2 171 8
  def loc_400 : location_info := LocationInfo file_1 172 2 174 3
  def loc_401 : location_info := LocationInfo file_1 176 2 190 3
  def loc_402 : location_info := LocationInfo file_1 176 21 186 3
  def loc_403 : location_info := LocationInfo file_1 177 4 185 5
  def loc_404 : location_info := LocationInfo file_1 177 36 181 5
  def loc_405 : location_info := LocationInfo file_1 178 6 178 32
  def loc_406 : location_info := LocationInfo file_1 179 6 179 29
  def loc_407 : location_info := LocationInfo file_1 180 6 180 20
  def loc_408 : location_info := LocationInfo file_1 180 6 180 15
  def loc_409 : location_info := LocationInfo file_1 180 6 180 10
  def loc_410 : location_info := LocationInfo file_1 180 6 180 10
  def loc_411 : location_info := LocationInfo file_1 180 8 180 9
  def loc_412 : location_info := LocationInfo file_1 180 8 180 9
  def loc_413 : location_info := LocationInfo file_1 180 18 180 19
  def loc_414 : location_info := LocationInfo file_1 180 18 180 19
  def loc_415 : location_info := LocationInfo file_1 179 6 179 12
  def loc_416 : location_info := LocationInfo file_1 179 6 179 12
  def loc_417 : location_info := LocationInfo file_1 179 13 179 24
  def loc_418 : location_info := LocationInfo file_1 179 14 179 24
  def loc_419 : location_info := LocationInfo file_1 179 14 179 18
  def loc_420 : location_info := LocationInfo file_1 179 14 179 18
  def loc_421 : location_info := LocationInfo file_1 179 16 179 17
  def loc_422 : location_info := LocationInfo file_1 179 16 179 17
  def loc_423 : location_info := LocationInfo file_1 179 26 179 27
  def loc_424 : location_info := LocationInfo file_1 179 26 179 27
  def loc_425 : location_info := LocationInfo file_1 178 6 178 7
  def loc_426 : location_info := LocationInfo file_1 178 10 178 31
  def loc_427 : location_info := LocationInfo file_1 178 10 178 18
  def loc_428 : location_info := LocationInfo file_1 178 10 178 18
  def loc_429 : location_info := LocationInfo file_1 178 19 178 30
  def loc_430 : location_info := LocationInfo file_1 178 20 178 30
  def loc_431 : location_info := LocationInfo file_1 178 20 178 24
  def loc_432 : location_info := LocationInfo file_1 178 20 178 24
  def loc_433 : location_info := LocationInfo file_1 178 22 178 23
  def loc_434 : location_info := LocationInfo file_1 178 22 178 23
  def loc_435 : location_info := LocationInfo file_1 181 11 185 5
  def loc_436 : location_info := LocationInfo file_1 182 6 182 24
  def loc_437 : location_info := LocationInfo file_1 183 6 183 37
  def loc_438 : location_info := LocationInfo file_1 184 6 184 15
  def loc_439 : location_info := LocationInfo file_1 184 6 184 8
  def loc_440 : location_info := LocationInfo file_1 184 7 184 8
  def loc_441 : location_info := LocationInfo file_1 184 7 184 8
  def loc_442 : location_info := LocationInfo file_1 184 11 184 14
  def loc_443 : location_info := LocationInfo file_1 184 11 184 14
  def loc_444 : location_info := LocationInfo file_1 183 6 183 11
  def loc_445 : location_info := LocationInfo file_1 183 6 183 11
  def loc_446 : location_info := LocationInfo file_1 183 12 183 31
  def loc_447 : location_info := LocationInfo file_1 183 33 183 35
  def loc_448 : location_info := LocationInfo file_1 183 33 183 35
  def loc_449 : location_info := LocationInfo file_1 183 34 183 35
  def loc_450 : location_info := LocationInfo file_1 183 34 183 35
  def loc_451 : location_info := LocationInfo file_1 182 6 182 9
  def loc_452 : location_info := LocationInfo file_1 182 12 182 23
  def loc_453 : location_info := LocationInfo file_1 182 12 182 23
  def loc_454 : location_info := LocationInfo file_1 182 12 182 16
  def loc_455 : location_info := LocationInfo file_1 182 12 182 16
  def loc_456 : location_info := LocationInfo file_1 182 14 182 15
  def loc_457 : location_info := LocationInfo file_1 182 14 182 15
  def loc_458 : location_info := LocationInfo file_1 177 7 177 35
  def loc_459 : location_info := LocationInfo file_1 177 7 177 17
  def loc_460 : location_info := LocationInfo file_1 177 7 177 17
  def loc_461 : location_info := LocationInfo file_1 177 7 177 11
  def loc_462 : location_info := LocationInfo file_1 177 7 177 11
  def loc_463 : location_info := LocationInfo file_1 177 9 177 10
  def loc_464 : location_info := LocationInfo file_1 177 9 177 10
  def loc_465 : location_info := LocationInfo file_1 177 21 177 35
  def loc_466 : location_info := LocationInfo file_1 186 9 190 3
  def loc_467 : location_info := LocationInfo file_1 186 26 188 3
  def loc_468 : location_info := LocationInfo file_1 187 4 187 27
  def loc_469 : location_info := LocationInfo file_1 187 4 187 10
  def loc_470 : location_info := LocationInfo file_1 187 4 187 10
  def loc_471 : location_info := LocationInfo file_1 187 11 187 22
  def loc_472 : location_info := LocationInfo file_1 187 12 187 22
  def loc_473 : location_info := LocationInfo file_1 187 12 187 16
  def loc_474 : location_info := LocationInfo file_1 187 12 187 16
  def loc_475 : location_info := LocationInfo file_1 187 14 187 15
  def loc_476 : location_info := LocationInfo file_1 187 14 187 15
  def loc_477 : location_info := LocationInfo file_1 187 24 187 25
  def loc_478 : location_info := LocationInfo file_1 187 24 187 25
  def loc_479 : location_info := LocationInfo file_1 188 9 190 3
  def loc_480 : location_info := LocationInfo file_1 189 4 189 28
  def loc_481 : location_info := LocationInfo file_1 189 4 189 10
  def loc_482 : location_info := LocationInfo file_1 189 4 189 10
  def loc_483 : location_info := LocationInfo file_1 189 11 189 23
  def loc_484 : location_info := LocationInfo file_1 189 12 189 23
  def loc_485 : location_info := LocationInfo file_1 189 12 189 16
  def loc_486 : location_info := LocationInfo file_1 189 12 189 16
  def loc_487 : location_info := LocationInfo file_1 189 14 189 15
  def loc_488 : location_info := LocationInfo file_1 189 14 189 15
  def loc_489 : location_info := LocationInfo file_1 189 25 189 26
  def loc_490 : location_info := LocationInfo file_1 189 25 189 26
  def loc_491 : location_info := LocationInfo file_1 186 12 186 25
  def loc_492 : location_info := LocationInfo file_1 186 12 186 13
  def loc_493 : location_info := LocationInfo file_1 186 12 186 13
  def loc_494 : location_info := LocationInfo file_1 186 16 186 25
  def loc_495 : location_info := LocationInfo file_1 186 16 186 25
  def loc_496 : location_info := LocationInfo file_1 186 16 186 20
  def loc_497 : location_info := LocationInfo file_1 186 16 186 20
  def loc_498 : location_info := LocationInfo file_1 186 18 186 19
  def loc_499 : location_info := LocationInfo file_1 186 18 186 19
  def loc_500 : location_info := LocationInfo file_1 176 5 176 19
  def loc_501 : location_info := LocationInfo file_1 176 5 176 6
  def loc_502 : location_info := LocationInfo file_1 176 5 176 6
  def loc_503 : location_info := LocationInfo file_1 176 10 176 19
  def loc_504 : location_info := LocationInfo file_1 176 10 176 19
  def loc_505 : location_info := LocationInfo file_1 176 10 176 14
  def loc_506 : location_info := LocationInfo file_1 176 10 176 14
  def loc_507 : location_info := LocationInfo file_1 176 12 176 13
  def loc_508 : location_info := LocationInfo file_1 176 12 176 13
  def loc_509 : location_info := LocationInfo file_1 172 27 174 3
  def loc_510 : location_info := LocationInfo file_1 173 4 173 11
  def loc_512 : location_info := LocationInfo file_1 172 2 174 3
  def loc_513 : location_info := LocationInfo file_1 172 5 172 25
  def loc_514 : location_info := LocationInfo file_1 172 5 172 7
  def loc_515 : location_info := LocationInfo file_1 172 5 172 7
  def loc_516 : location_info := LocationInfo file_1 172 6 172 7
  def loc_517 : location_info := LocationInfo file_1 172 6 172 7
  def loc_518 : location_info := LocationInfo file_1 172 11 172 25
  def loc_521 : location_info := LocationInfo file_1 198 2 198 17
  def loc_522 : location_info := LocationInfo file_1 198 9 198 16
  def loc_523 : location_info := LocationInfo file_1 198 9 198 14
  def loc_524 : location_info := LocationInfo file_1 198 9 198 14
  def loc_527 : location_info := LocationInfo file_1 207 2 207 19
  def loc_528 : location_info := LocationInfo file_1 207 9 207 18
  def loc_529 : location_info := LocationInfo file_1 207 9 207 13
  def loc_530 : location_info := LocationInfo file_1 207 9 207 13
  def loc_531 : location_info := LocationInfo file_1 207 14 207 17
  def loc_532 : location_info := LocationInfo file_1 207 14 207 17
  def loc_535 : location_info := LocationInfo file_1 215 2 215 15
  def loc_536 : location_info := LocationInfo file_1 215 2 215 11
  def loc_537 : location_info := LocationInfo file_1 215 2 215 11
  def loc_538 : location_info := LocationInfo file_1 215 12 215 13
  def loc_539 : location_info := LocationInfo file_1 215 12 215 13
  def loc_542 : location_info := LocationInfo file_1 225 2 225 22
  def loc_543 : location_info := LocationInfo file_1 225 9 225 21
  def loc_544 : location_info := LocationInfo file_1 225 9 225 15
  def loc_545 : location_info := LocationInfo file_1 225 9 225 15
  def loc_546 : location_info := LocationInfo file_1 225 16 225 17
  def loc_547 : location_info := LocationInfo file_1 225 16 225 17
  def loc_548 : location_info := LocationInfo file_1 225 19 225 20
  def loc_549 : location_info := LocationInfo file_1 225 19 225 20
  def loc_552 : location_info := LocationInfo file_1 234 2 234 15
  def loc_553 : location_info := LocationInfo file_1 234 2 234 8
  def loc_554 : location_info := LocationInfo file_1 234 2 234 8
  def loc_555 : location_info := LocationInfo file_1 234 9 234 10
  def loc_556 : location_info := LocationInfo file_1 234 9 234 10
  def loc_557 : location_info := LocationInfo file_1 234 12 234 13
  def loc_558 : location_info := LocationInfo file_1 234 12 234 13
  def loc_561 : location_info := LocationInfo file_1 243 2 243 15
  def loc_562 : location_info := LocationInfo file_1 243 2 243 8
  def loc_563 : location_info := LocationInfo file_1 243 2 243 8
  def loc_564 : location_info := LocationInfo file_1 243 9 243 10
  def loc_565 : location_info := LocationInfo file_1 243 9 243 10
  def loc_566 : location_info := LocationInfo file_1 243 12 243 13
  def loc_567 : location_info := LocationInfo file_1 243 12 243 13
  def loc_570 : location_info := LocationInfo file_1 250 2 250 22
  def loc_571 : location_info := LocationInfo file_1 251 2 251 15
  def loc_572 : location_info := LocationInfo file_1 255 2 255 17
  def loc_573 : location_info := LocationInfo file_1 257 2 257 25
  def loc_574 : location_info := LocationInfo file_1 258 2 258 25
  def loc_575 : location_info := LocationInfo file_1 260 2 260 17
  def loc_576 : location_info := LocationInfo file_1 263 2 263 17
  def loc_577 : location_info := LocationInfo file_1 264 2 264 25
  def loc_578 : location_info := LocationInfo file_1 266 2 266 17
  def loc_579 : location_info := LocationInfo file_1 269 2 269 17
  def loc_580 : location_info := LocationInfo file_1 271 2 271 11
  def loc_581 : location_info := LocationInfo file_1 271 9 271 10
  def loc_582 : location_info := LocationInfo file_1 269 2 269 12
  def loc_583 : location_info := LocationInfo file_1 269 2 269 12
  def loc_584 : location_info := LocationInfo file_1 269 13 269 15
  def loc_585 : location_info := LocationInfo file_1 269 14 269 15
  def loc_586 : location_info := LocationInfo file_1 266 2 266 9
  def loc_587 : location_info := LocationInfo file_1 266 2 266 9
  def loc_588 : location_info := LocationInfo file_1 266 10 266 12
  def loc_589 : location_info := LocationInfo file_1 266 11 266 12
  def loc_590 : location_info := LocationInfo file_1 266 14 266 15
  def loc_591 : location_info := LocationInfo file_1 264 9 264 23
  def loc_592 : location_info := LocationInfo file_1 264 9 264 16
  def loc_593 : location_info := LocationInfo file_1 264 9 264 16
  def loc_594 : location_info := LocationInfo file_1 264 17 264 19
  def loc_595 : location_info := LocationInfo file_1 264 18 264 19
  def loc_596 : location_info := LocationInfo file_1 264 21 264 22
  def loc_597 : location_info := LocationInfo file_1 263 2 263 9
  def loc_598 : location_info := LocationInfo file_1 263 2 263 9
  def loc_599 : location_info := LocationInfo file_1 263 10 263 12
  def loc_600 : location_info := LocationInfo file_1 263 11 263 12
  def loc_601 : location_info := LocationInfo file_1 263 14 263 15
  def loc_602 : location_info := LocationInfo file_1 260 2 260 9
  def loc_603 : location_info := LocationInfo file_1 260 2 260 9
  def loc_604 : location_info := LocationInfo file_1 260 10 260 12
  def loc_605 : location_info := LocationInfo file_1 260 11 260 12
  def loc_606 : location_info := LocationInfo file_1 260 14 260 15
  def loc_607 : location_info := LocationInfo file_1 258 9 258 23
  def loc_608 : location_info := LocationInfo file_1 258 9 258 16
  def loc_609 : location_info := LocationInfo file_1 258 9 258 16
  def loc_610 : location_info := LocationInfo file_1 258 17 258 19
  def loc_611 : location_info := LocationInfo file_1 258 18 258 19
  def loc_612 : location_info := LocationInfo file_1 258 21 258 22
  def loc_613 : location_info := LocationInfo file_1 257 9 257 23
  def loc_614 : location_info := LocationInfo file_1 257 9 257 16
  def loc_615 : location_info := LocationInfo file_1 257 9 257 16
  def loc_616 : location_info := LocationInfo file_1 257 17 257 19
  def loc_617 : location_info := LocationInfo file_1 257 18 257 19
  def loc_618 : location_info := LocationInfo file_1 257 21 257 22
  def loc_619 : location_info := LocationInfo file_1 255 2 255 9
  def loc_620 : location_info := LocationInfo file_1 255 2 255 9
  def loc_621 : location_info := LocationInfo file_1 255 10 255 12
  def loc_622 : location_info := LocationInfo file_1 255 11 255 12
  def loc_623 : location_info := LocationInfo file_1 255 14 255 15
  def loc_624 : location_info := LocationInfo file_1 251 2 251 3
  def loc_625 : location_info := LocationInfo file_1 251 6 251 14
  def loc_626 : location_info := LocationInfo file_1 251 6 251 11
  def loc_627 : location_info := LocationInfo file_1 251 6 251 11
  def loc_628 : location_info := LocationInfo file_1 251 12 251 13
  def loc_629 : location_info := LocationInfo file_1 250 13 250 21
  def loc_630 : location_info := LocationInfo file_1 250 13 250 19
  def loc_631 : location_info := LocationInfo file_1 250 13 250 19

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
      (some "key", it_layout i32),
      (none, Layout 4 0)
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
      ("key", it_layout i32)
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
        LocInfoE loc_26 ((LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("node")))) at{struct_tree} "key") <-{ IntOp i32 }
          LocInfoE loc_29 (use{IntOp i32} (LocInfoE loc_30 ("key"))) ;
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
      ("key", it_layout i32),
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
        LocInfoE loc_55 ((LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("node")))) at{struct_tree} "key") <-{ IntOp i32 }
          LocInfoE loc_58 (use{IntOp i32} (LocInfoE loc_59 ("key"))) ;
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
      ("k", it_layout i32)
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
        if{IntOp i32, some "#2"}: LocInfoE loc_150 ((LocInfoE loc_151 (use{IntOp i32} (LocInfoE loc_152 ((LocInfoE loc_153 (!{PtrOp} (LocInfoE loc_155 (!{PtrOp} (LocInfoE loc_156 ("t")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_157 (use{IntOp i32} (LocInfoE loc_158 ("k")))))
        then
        locinfo: loc_147 ;
          Goto "#6"
        else
        locinfo: loc_138 ;
          Goto "#7"
      ]> (
      <[ "#2" :=
        locinfo: loc_138 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_138 ((LocInfoE loc_139 (use{IntOp i32} (LocInfoE loc_140 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_141 (use{IntOp i32} (LocInfoE loc_142 ((LocInfoE loc_143 (!{PtrOp} (LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("t")))))) at{struct_tree} "key")))))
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
               LocInfoE loc_123 (use{IntOp i32} (LocInfoE loc_124 ("k"))) ]))
      ]> (
      <[ "#4" :=
        locinfo: loc_125 ;
        Return (LocInfoE loc_126 (Call (LocInfoE loc_128 (global_member_rec)) [ LocInfoE loc_129 (&(LocInfoE loc_130 ((LocInfoE loc_131 (!{PtrOp} (LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("t")))))) at{struct_tree} "left"))) ,
               LocInfoE loc_135 (use{IntOp i32} (LocInfoE loc_136 ("k"))) ]))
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
      ("k", it_layout i32)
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
        if{IntOp i32, some "#4"}: LocInfoE loc_207 ((LocInfoE loc_208 (use{IntOp i32} (LocInfoE loc_209 ((LocInfoE loc_210 (!{PtrOp} (LocInfoE loc_212 (!{PtrOp} (LocInfoE loc_213 ("cur")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_214 (use{IntOp i32} (LocInfoE loc_215 ("k")))))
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
        if{IntOp i32, none}: LocInfoE loc_195 ((LocInfoE loc_196 (use{IntOp i32} (LocInfoE loc_197 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_198 (use{IntOp i32} (LocInfoE loc_199 ((LocInfoE loc_200 (!{PtrOp} (LocInfoE loc_202 (!{PtrOp} (LocInfoE loc_203 ("cur")))))) at{struct_tree} "key")))))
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
      ("k", it_layout i32)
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
          LocInfoE loc_240 (use{IntOp i32} (LocInfoE loc_241 ("k"))) ,
          LocInfoE loc_242 (NULL) ]) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_282 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_282 ((LocInfoE loc_283 (use{IntOp i32} (LocInfoE loc_284 ((LocInfoE loc_285 (!{PtrOp} (LocInfoE loc_287 (!{PtrOp} (LocInfoE loc_288 ("t")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_289 (use{IntOp i32} (LocInfoE loc_290 ("k")))))
        then
        locinfo: loc_279 ;
          Goto "#6"
        else
        locinfo: loc_270 ;
          Goto "#7"
      ]> (
      <[ "#3" :=
        locinfo: loc_270 ;
        if{IntOp i32, none}: LocInfoE loc_270 ((LocInfoE loc_271 (use{IntOp i32} (LocInfoE loc_272 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_273 (use{IntOp i32} (LocInfoE loc_274 ((LocInfoE loc_275 (!{PtrOp} (LocInfoE loc_277 (!{PtrOp} (LocInfoE loc_278 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_247 ;
          Goto "#4"
        else
        locinfo: loc_259 ;
          Goto "#5"
      ]> (
      <[ "#4" :=
        locinfo: loc_247 ;
        expr: (LocInfoE loc_247 (Call (LocInfoE loc_249 (global_insert_rec)) [ LocInfoE loc_250 (&(LocInfoE loc_251 ((LocInfoE loc_252 (!{PtrOp} (LocInfoE loc_254 (!{PtrOp} (LocInfoE loc_255 ("t")))))) at{struct_tree} "left"))) ,
        LocInfoE loc_256 (use{IntOp i32} (LocInfoE loc_257 ("k"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#5" :=
        locinfo: loc_259 ;
        expr: (LocInfoE loc_259 (Call (LocInfoE loc_261 (global_insert_rec)) [ LocInfoE loc_262 (&(LocInfoE loc_263 ((LocInfoE loc_264 (!{PtrOp} (LocInfoE loc_266 (!{PtrOp} (LocInfoE loc_267 ("t")))))) at{struct_tree} "right"))) ,
        LocInfoE loc_268 (use{IntOp i32} (LocInfoE loc_269 ("k"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#6" :=
        locinfo: loc_279 ;
        Return (VOID)
      ]> (
      <[ "#7" :=
        locinfo: loc_270 ;
        Goto "#3"
      ]> ∅)))))))
    )
  }

  /- Definition of function [insert]. -/
  def impl_insert (global_node : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout i32)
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
        if{IntOp i32, some "#4"}: LocInfoE loc_345 ((LocInfoE loc_346 (use{IntOp i32} (LocInfoE loc_347 ((LocInfoE loc_348 (!{PtrOp} (LocInfoE loc_350 (!{PtrOp} (LocInfoE loc_351 ("cur")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_352 (use{IntOp i32} (LocInfoE loc_353 ("k")))))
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
          LocInfoE loc_309 (use{IntOp i32} (LocInfoE loc_310 ("k"))) ,
          LocInfoE loc_311 (NULL) ]) ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_333 ;
        if{IntOp i32, none}: LocInfoE loc_333 ((LocInfoE loc_334 (use{IntOp i32} (LocInfoE loc_335 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_336 (use{IntOp i32} (LocInfoE loc_337 ((LocInfoE loc_338 (!{PtrOp} (LocInfoE loc_340 (!{PtrOp} (LocInfoE loc_341 ("cur")))))) at{struct_tree} "key")))))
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
        Return (LocInfoE loc_381 (use{IntOp i32} (LocInfoE loc_382 ((LocInfoE loc_383 (!{PtrOp} (LocInfoE loc_385 (!{PtrOp} (LocInfoE loc_386 ("t")))))) at{struct_tree} "key"))))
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
      ("k", it_layout i32)
    ],
    f_local_vars := [
      ("m", it_layout i32),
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
        if{IntOp i32, none}: LocInfoE loc_500 ((LocInfoE loc_501 (use{IntOp i32} (LocInfoE loc_502 ("k")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_503 (use{IntOp i32} (LocInfoE loc_504 ((LocInfoE loc_505 (!{PtrOp} (LocInfoE loc_507 (!{PtrOp} (LocInfoE loc_508 ("t")))))) at{struct_tree} "key")))))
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
        LocInfoE loc_425 ("m") <-{ IntOp i32 }
          LocInfoE loc_426 (Call (LocInfoE loc_428 (global_tree_max)) [ LocInfoE loc_429 (&(LocInfoE loc_430 ((LocInfoE loc_431 (!{PtrOp} (LocInfoE loc_433 (!{PtrOp} (LocInfoE loc_434 ("t")))))) at{struct_tree} "left"))) ]) ;
        locinfo: loc_406 ;
        expr: (LocInfoE loc_406 (Call (LocInfoE loc_416 (global_remove)) [ LocInfoE loc_417 (&(LocInfoE loc_418 ((LocInfoE loc_419 (!{PtrOp} (LocInfoE loc_421 (!{PtrOp} (LocInfoE loc_422 ("t")))))) at{struct_tree} "left"))) ,
        LocInfoE loc_423 (use{IntOp i32} (LocInfoE loc_424 ("m"))) ])) ;
        locinfo: loc_407 ;
        LocInfoE loc_408 ((LocInfoE loc_409 (!{PtrOp} (LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("t")))))) at{struct_tree} "key") <-{ IntOp i32 }
          LocInfoE loc_413 (use{IntOp i32} (LocInfoE loc_414 ("m"))) ;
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
        if{IntOp i32, none}: LocInfoE loc_491 ((LocInfoE loc_492 (use{IntOp i32} (LocInfoE loc_493 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_494 (use{IntOp i32} (LocInfoE loc_495 ((LocInfoE loc_496 (!{PtrOp} (LocInfoE loc_498 (!{PtrOp} (LocInfoE loc_499 ("t")))))) at{struct_tree} "key")))))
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
        LocInfoE loc_477 (use{IntOp i32} (LocInfoE loc_478 ("k"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#7" :=
        locinfo: loc_480 ;
        expr: (LocInfoE loc_480 (Call (LocInfoE loc_482 (global_remove)) [ LocInfoE loc_483 (&(LocInfoE loc_484 ((LocInfoE loc_485 (!{PtrOp} (LocInfoE loc_487 (!{PtrOp} (LocInfoE loc_488 ("t")))))) at{struct_tree} "right"))) ,
        LocInfoE loc_489 (use{IntOp i32} (LocInfoE loc_490 ("k"))) ])) ;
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

  /- Definition of function [sempty]. -/
  def impl_sempty (global_empty : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_521 ;
        Return (LocInfoE loc_522 (Call (LocInfoE loc_524 (global_empty)) [  ]))
      ]> ∅
    )
  }

  /- Definition of function [sinit]. -/
  def impl_sinit (global_init : loc): function := {
    f_args := [
      ("key", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_527 ;
        Return (LocInfoE loc_528 (Call (LocInfoE loc_530 (global_init)) [ LocInfoE loc_531 (use{IntOp i32} (LocInfoE loc_532 ("key"))) ]))
      ]> ∅
    )
  }

  /- Definition of function [sfree_tree]. -/
  def impl_sfree_tree (global_free_tree : loc): function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_535 ;
        expr: (LocInfoE loc_535 (Call (LocInfoE loc_537 (global_free_tree)) [ LocInfoE loc_538 (use{PtrOp} (LocInfoE loc_539 ("t"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [smember]. -/
  def impl_smember (global_member : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_542 ;
        Return (LocInfoE loc_543 (Call (LocInfoE loc_545 (global_member)) [ LocInfoE loc_546 (use{PtrOp} (LocInfoE loc_547 ("t"))) ,
               LocInfoE loc_548 (use{IntOp i32} (LocInfoE loc_549 ("k"))) ]))
      ]> ∅
    )
  }

  /- Definition of function [sinsert]. -/
  def impl_sinsert (global_insert : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_552 ;
        expr: (LocInfoE loc_552 (Call (LocInfoE loc_554 (global_insert)) [ LocInfoE loc_555 (use{PtrOp} (LocInfoE loc_556 ("t"))) ,
        LocInfoE loc_557 (use{IntOp i32} (LocInfoE loc_558 ("k"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [sremove]. -/
  def impl_sremove (global_remove : loc): function := {
    f_args := [
      ("t", void*),
      ("k", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_561 ;
        expr: (LocInfoE loc_561 (Call (LocInfoE loc_563 (global_remove)) [ LocInfoE loc_564 (use{PtrOp} (LocInfoE loc_565 ("t"))) ,
        LocInfoE loc_566 (use{IntOp i32} (LocInfoE loc_567 ("k"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [main]. -/
  def impl_main (global_sempty global_sfree_tree global_sinit global_sinsert global_smember global_sremove : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("t", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "t" <-{ PtrOp }
          LocInfoE loc_629 (Call (LocInfoE loc_631 (global_sempty)) [  ]) ;
        locinfo: loc_571 ;
        LocInfoE loc_624 ("t") <-{ PtrOp }
          LocInfoE loc_625 (Call (LocInfoE loc_627 (global_sinit)) [ LocInfoE loc_628 (i2v 3 i32) ]) ;
        locinfo: loc_572 ;
        expr: (LocInfoE loc_572 (Call (LocInfoE loc_620 (global_sinsert)) [ LocInfoE loc_621 (&(LocInfoE loc_622 ("t"))) ,
        LocInfoE loc_623 (i2v 2 i32) ])) ;
        locinfo: loc_573 ;
        assert{BoolOp}: (LocInfoE loc_613 (Call (LocInfoE loc_615 (global_smember)) [ LocInfoE loc_616 (&(LocInfoE loc_617 ("t"))) ,
        LocInfoE loc_618 (i2v 2 i32) ])) ;
        locinfo: loc_574 ;
        assert{BoolOp}: (LocInfoE loc_607 (Call (LocInfoE loc_609 (global_smember)) [ LocInfoE loc_610 (&(LocInfoE loc_611 ("t"))) ,
        LocInfoE loc_612 (i2v 3 i32) ])) ;
        locinfo: loc_575 ;
        expr: (LocInfoE loc_575 (Call (LocInfoE loc_603 (global_sremove)) [ LocInfoE loc_604 (&(LocInfoE loc_605 ("t"))) ,
        LocInfoE loc_606 (i2v 3 i32) ])) ;
        locinfo: loc_576 ;
        expr: (LocInfoE loc_576 (Call (LocInfoE loc_598 (global_sinsert)) [ LocInfoE loc_599 (&(LocInfoE loc_600 ("t"))) ,
        LocInfoE loc_601 (i2v 3 i32) ])) ;
        locinfo: loc_577 ;
        assert{BoolOp}: (LocInfoE loc_591 (Call (LocInfoE loc_593 (global_smember)) [ LocInfoE loc_594 (&(LocInfoE loc_595 ("t"))) ,
        LocInfoE loc_596 (i2v 2 i32) ])) ;
        locinfo: loc_578 ;
        expr: (LocInfoE loc_578 (Call (LocInfoE loc_587 (global_sremove)) [ LocInfoE loc_588 (&(LocInfoE loc_589 ("t"))) ,
        LocInfoE loc_590 (i2v 3 i32) ])) ;
        locinfo: loc_579 ;
        expr: (LocInfoE loc_579 (Call (LocInfoE loc_583 (global_sfree_tree)) [ LocInfoE loc_584 (&(LocInfoE loc_585 ("t"))) ])) ;
        locinfo: loc_580 ;
        Return (LocInfoE loc_581 (i2v 0 i32))
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t08_tree.generated_code
