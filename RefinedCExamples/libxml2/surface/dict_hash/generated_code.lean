import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.libxml2.surface.dict_hash.generated_code
/- Generated from [libxml2/surface/dict_hash.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section code
  def file_0 : String := "libxml2/surface/dict_hash.c"
  def loc_2 : location_info := LocationInfo file_0 37 4 37 13
  def loc_3 : location_info := LocationInfo file_0 38 4 38 60
  def loc_4 : location_info := LocationInfo file_0 40 4 40 43
  def loc_5 : location_info := LocationInfo file_0 40 10 40 42
  def loc_6 : location_info := LocationInfo file_0 40 11 40 28
  def loc_7 : location_info := LocationInfo file_0 40 12 40 14
  def loc_8 : location_info := LocationInfo file_0 40 12 40 14
  def loc_9 : location_info := LocationInfo file_0 40 17 40 27
  def loc_10 : location_info := LocationInfo file_0 40 31 40 41
  def loc_11 : location_info := LocationInfo file_0 38 4 38 6
  def loc_12 : location_info := LocationInfo file_0 38 4 38 60
  def loc_13 : location_info := LocationInfo file_0 38 4 38 60
  def loc_14 : location_info := LocationInfo file_0 38 4 38 6
  def loc_15 : location_info := LocationInfo file_0 38 10 38 59
  def loc_16 : location_info := LocationInfo file_0 38 11 38 22
  def loc_17 : location_info := LocationInfo file_0 38 11 38 15
  def loc_18 : location_info := LocationInfo file_0 38 11 38 15
  def loc_19 : location_info := LocationInfo file_0 38 19 38 22
  def loc_20 : location_info := LocationInfo file_0 38 25 38 58
  def loc_21 : location_info := LocationInfo file_0 38 25 38 44
  def loc_22 : location_info := LocationInfo file_0 38 26 38 30
  def loc_23 : location_info := LocationInfo file_0 38 26 38 30
  def loc_24 : location_info := LocationInfo file_0 38 33 38 43
  def loc_25 : location_info := LocationInfo file_0 38 48 38 58
  def loc_26 : location_info := LocationInfo file_0 38 49 38 51
  def loc_27 : location_info := LocationInfo file_0 38 54 38 57
  def loc_28 : location_info := LocationInfo file_0 37 4 37 6
  def loc_29 : location_info := LocationInfo file_0 37 4 37 13
  def loc_30 : location_info := LocationInfo file_0 37 4 37 13
  def loc_31 : location_info := LocationInfo file_0 37 4 37 6
  def loc_32 : location_info := LocationInfo file_0 37 10 37 12
  def loc_33 : location_info := LocationInfo file_0 37 10 37 12
  def loc_36 : location_info := LocationInfo file_0 53 4 53 23
  def loc_37 : location_info := LocationInfo file_0 54 4 54 23
  def loc_38 : location_info := LocationInfo file_0 55 4 55 102
  def loc_39 : location_info := LocationInfo file_0 57 4 57 13
  def loc_40 : location_info := LocationInfo file_0 58 4 58 80
  def loc_41 : location_info := LocationInfo file_0 59 4 59 63
  def loc_42 : location_info := LocationInfo file_0 61 4 61 32
  def loc_43 : location_info := LocationInfo file_0 61 10 61 31
  def loc_44 : location_info := LocationInfo file_0 61 11 61 17
  def loc_45 : location_info := LocationInfo file_0 61 11 61 17
  def loc_46 : location_info := LocationInfo file_0 61 20 61 30
  def loc_47 : location_info := LocationInfo file_0 59 4 59 8
  def loc_48 : location_info := LocationInfo file_0 59 4 59 8
  def loc_49 : location_info := LocationInfo file_0 59 4 59 5
  def loc_50 : location_info := LocationInfo file_0 59 4 59 5
  def loc_51 : location_info := LocationInfo file_0 59 6 59 7
  def loc_52 : location_info := LocationInfo file_0 59 11 59 62
  def loc_53 : location_info := LocationInfo file_0 59 12 59 24
  def loc_54 : location_info := LocationInfo file_0 59 12 59 16
  def loc_55 : location_info := LocationInfo file_0 59 12 59 16
  def loc_56 : location_info := LocationInfo file_0 59 20 59 24
  def loc_57 : location_info := LocationInfo file_0 59 27 59 61
  def loc_58 : location_info := LocationInfo file_0 59 27 59 46
  def loc_59 : location_info := LocationInfo file_0 59 28 59 32
  def loc_60 : location_info := LocationInfo file_0 59 28 59 32
  def loc_61 : location_info := LocationInfo file_0 59 35 59 45
  def loc_62 : location_info := LocationInfo file_0 59 50 59 61
  def loc_63 : location_info := LocationInfo file_0 59 51 59 53
  def loc_64 : location_info := LocationInfo file_0 59 56 59 60
  def loc_65 : location_info := LocationInfo file_0 58 4 58 8
  def loc_66 : location_info := LocationInfo file_0 58 4 58 8
  def loc_67 : location_info := LocationInfo file_0 58 4 58 5
  def loc_68 : location_info := LocationInfo file_0 58 4 58 5
  def loc_69 : location_info := LocationInfo file_0 58 6 58 7
  def loc_70 : location_info := LocationInfo file_0 58 11 58 79
  def loc_71 : location_info := LocationInfo file_0 58 11 58 67
  def loc_72 : location_info := LocationInfo file_0 58 11 58 62
  def loc_73 : location_info := LocationInfo file_0 58 12 58 24
  def loc_74 : location_info := LocationInfo file_0 58 12 58 16
  def loc_75 : location_info := LocationInfo file_0 58 12 58 16
  def loc_76 : location_info := LocationInfo file_0 58 20 58 24
  def loc_77 : location_info := LocationInfo file_0 58 27 58 61
  def loc_78 : location_info := LocationInfo file_0 58 27 58 46
  def loc_79 : location_info := LocationInfo file_0 58 28 58 32
  def loc_80 : location_info := LocationInfo file_0 58 28 58 32
  def loc_81 : location_info := LocationInfo file_0 58 35 58 45
  def loc_82 : location_info := LocationInfo file_0 58 50 58 61
  def loc_83 : location_info := LocationInfo file_0 58 51 58 53
  def loc_84 : location_info := LocationInfo file_0 58 56 58 60
  def loc_85 : location_info := LocationInfo file_0 58 65 58 67
  def loc_86 : location_info := LocationInfo file_0 58 65 58 67
  def loc_87 : location_info := LocationInfo file_0 58 70 58 79
  def loc_88 : location_info := LocationInfo file_0 58 71 58 73
  def loc_89 : location_info := LocationInfo file_0 58 71 58 73
  def loc_90 : location_info := LocationInfo file_0 58 77 58 78
  def loc_91 : location_info := LocationInfo file_0 57 4 57 6
  def loc_92 : location_info := LocationInfo file_0 57 4 57 13
  def loc_93 : location_info := LocationInfo file_0 57 4 57 13
  def loc_94 : location_info := LocationInfo file_0 57 4 57 6
  def loc_95 : location_info := LocationInfo file_0 57 10 57 12
  def loc_96 : location_info := LocationInfo file_0 57 10 57 12
  def loc_97 : location_info := LocationInfo file_0 55 22 55 101
  def loc_98 : location_info := LocationInfo file_0 55 22 55 97
  def loc_99 : location_info := LocationInfo file_0 55 23 55 47
  def loc_100 : location_info := LocationInfo file_0 55 23 55 40
  def loc_101 : location_info := LocationInfo file_0 55 24 55 26
  def loc_102 : location_info := LocationInfo file_0 55 24 55 26
  def loc_103 : location_info := LocationInfo file_0 55 29 55 39
  def loc_104 : location_info := LocationInfo file_0 55 44 55 47
  def loc_105 : location_info := LocationInfo file_0 55 50 55 96
  def loc_106 : location_info := LocationInfo file_0 55 50 55 82
  def loc_107 : location_info := LocationInfo file_0 55 51 55 68
  def loc_108 : location_info := LocationInfo file_0 55 52 55 54
  def loc_109 : location_info := LocationInfo file_0 55 52 55 54
  def loc_110 : location_info := LocationInfo file_0 55 57 55 67
  def loc_111 : location_info := LocationInfo file_0 55 71 55 81
  def loc_112 : location_info := LocationInfo file_0 55 86 55 96
  def loc_113 : location_info := LocationInfo file_0 55 87 55 89
  def loc_114 : location_info := LocationInfo file_0 55 92 55 95
  def loc_115 : location_info := LocationInfo file_0 55 100 55 101
  def loc_118 : location_info := LocationInfo file_0 54 18 54 22
  def loc_119 : location_info := LocationInfo file_0 54 18 54 22
  def loc_120 : location_info := LocationInfo file_0 54 18 54 22
  def loc_121 : location_info := LocationInfo file_0 54 18 54 19
  def loc_122 : location_info := LocationInfo file_0 54 18 54 19
  def loc_123 : location_info := LocationInfo file_0 54 20 54 21
  def loc_126 : location_info := LocationInfo file_0 53 18 53 22
  def loc_127 : location_info := LocationInfo file_0 53 18 53 22
  def loc_128 : location_info := LocationInfo file_0 53 18 53 22
  def loc_129 : location_info := LocationInfo file_0 53 18 53 19
  def loc_130 : location_info := LocationInfo file_0 53 18 53 19
  def loc_131 : location_info := LocationInfo file_0 53 20 53 21
  def loc_136 : location_info := LocationInfo file_0 110 4 110 20
  def loc_137 : location_info := LocationInfo file_0 111 4 111 13
  def loc_138 : location_info := LocationInfo file_0 114 4 114 103
  def loc_139 : location_info := LocationInfo file_0 119 4 124 5
  def loc_140 : location_info := LocationInfo file_0 119 9 119 14
  def loc_141 : location_info := LocationInfo file_0 119 4 124 5
  def loc_142 : location_info := LocationInfo file_0 127 4 127 309
  def loc_143 : location_info := LocationInfo file_0 129 4 129 14
  def loc_144 : location_info := LocationInfo file_0 130 4 130 28
  def loc_145 : location_info := LocationInfo file_0 130 10 130 27
  def loc_146 : location_info := LocationInfo file_0 130 11 130 13
  def loc_147 : location_info := LocationInfo file_0 130 11 130 13
  def loc_148 : location_info := LocationInfo file_0 130 16 130 26
  def loc_149 : location_info := LocationInfo file_0 130 17 130 19
  def loc_150 : location_info := LocationInfo file_0 130 23 130 25
  def loc_151 : location_info := LocationInfo file_0 129 4 129 9
  def loc_152 : location_info := LocationInfo file_0 129 5 129 9
  def loc_153 : location_info := LocationInfo file_0 129 5 129 9
  def loc_154 : location_info := LocationInfo file_0 129 12 129 13
  def loc_155 : location_info := LocationInfo file_0 129 12 129 13
  def loc_157 : location_info := LocationInfo file_0 127 7 127 298
  def loc_158 : location_info := LocationInfo file_0 127 9 127 18
  def loc_159 : location_info := LocationInfo file_0 127 19 127 77
  def loc_160 : location_info := LocationInfo file_0 127 78 127 87
  def loc_161 : location_info := LocationInfo file_0 127 88 127 144
  def loc_162 : location_info := LocationInfo file_0 127 145 127 154
  def loc_163 : location_info := LocationInfo file_0 127 155 127 211
  def loc_164 : location_info := LocationInfo file_0 127 212 127 221
  def loc_165 : location_info := LocationInfo file_0 127 222 127 278
  def loc_166 : location_info := LocationInfo file_0 127 279 127 296
  def loc_167 : location_info := LocationInfo file_0 127 279 127 281
  def loc_168 : location_info := LocationInfo file_0 127 279 127 296
  def loc_169 : location_info := LocationInfo file_0 127 279 127 296
  def loc_170 : location_info := LocationInfo file_0 127 279 127 281
  def loc_171 : location_info := LocationInfo file_0 127 285 127 295
  def loc_172 : location_info := LocationInfo file_0 127 222 127 224
  def loc_173 : location_info := LocationInfo file_0 127 222 127 278
  def loc_174 : location_info := LocationInfo file_0 127 222 127 278
  def loc_175 : location_info := LocationInfo file_0 127 222 127 224
  def loc_176 : location_info := LocationInfo file_0 127 228 127 277
  def loc_177 : location_info := LocationInfo file_0 127 229 127 255
  def loc_178 : location_info := LocationInfo file_0 127 229 127 248
  def loc_179 : location_info := LocationInfo file_0 127 230 127 234
  def loc_180 : location_info := LocationInfo file_0 127 230 127 234
  def loc_181 : location_info := LocationInfo file_0 127 237 127 247
  def loc_182 : location_info := LocationInfo file_0 127 252 127 255
  def loc_183 : location_info := LocationInfo file_0 127 258 127 276
  def loc_184 : location_info := LocationInfo file_0 127 258 127 262
  def loc_185 : location_info := LocationInfo file_0 127 258 127 262
  def loc_186 : location_info := LocationInfo file_0 127 266 127 276
  def loc_187 : location_info := LocationInfo file_0 127 267 127 269
  def loc_188 : location_info := LocationInfo file_0 127 272 127 275
  def loc_189 : location_info := LocationInfo file_0 127 212 127 214
  def loc_190 : location_info := LocationInfo file_0 127 212 127 221
  def loc_191 : location_info := LocationInfo file_0 127 212 127 221
  def loc_192 : location_info := LocationInfo file_0 127 212 127 214
  def loc_193 : location_info := LocationInfo file_0 127 218 127 220
  def loc_194 : location_info := LocationInfo file_0 127 218 127 220
  def loc_195 : location_info := LocationInfo file_0 127 155 127 157
  def loc_196 : location_info := LocationInfo file_0 127 155 127 211
  def loc_197 : location_info := LocationInfo file_0 127 155 127 211
  def loc_198 : location_info := LocationInfo file_0 127 155 127 157
  def loc_199 : location_info := LocationInfo file_0 127 161 127 210
  def loc_200 : location_info := LocationInfo file_0 127 162 127 173
  def loc_201 : location_info := LocationInfo file_0 127 162 127 166
  def loc_202 : location_info := LocationInfo file_0 127 162 127 166
  def loc_203 : location_info := LocationInfo file_0 127 170 127 173
  def loc_204 : location_info := LocationInfo file_0 127 176 127 209
  def loc_205 : location_info := LocationInfo file_0 127 176 127 195
  def loc_206 : location_info := LocationInfo file_0 127 177 127 181
  def loc_207 : location_info := LocationInfo file_0 127 177 127 181
  def loc_208 : location_info := LocationInfo file_0 127 184 127 194
  def loc_209 : location_info := LocationInfo file_0 127 199 127 209
  def loc_210 : location_info := LocationInfo file_0 127 200 127 202
  def loc_211 : location_info := LocationInfo file_0 127 205 127 208
  def loc_212 : location_info := LocationInfo file_0 127 145 127 147
  def loc_213 : location_info := LocationInfo file_0 127 145 127 154
  def loc_214 : location_info := LocationInfo file_0 127 145 127 154
  def loc_215 : location_info := LocationInfo file_0 127 145 127 147
  def loc_216 : location_info := LocationInfo file_0 127 151 127 153
  def loc_217 : location_info := LocationInfo file_0 127 151 127 153
  def loc_218 : location_info := LocationInfo file_0 127 88 127 90
  def loc_219 : location_info := LocationInfo file_0 127 88 127 144
  def loc_220 : location_info := LocationInfo file_0 127 88 127 144
  def loc_221 : location_info := LocationInfo file_0 127 88 127 90
  def loc_222 : location_info := LocationInfo file_0 127 94 127 143
  def loc_223 : location_info := LocationInfo file_0 127 95 127 121
  def loc_224 : location_info := LocationInfo file_0 127 95 127 114
  def loc_225 : location_info := LocationInfo file_0 127 96 127 100
  def loc_226 : location_info := LocationInfo file_0 127 96 127 100
  def loc_227 : location_info := LocationInfo file_0 127 103 127 113
  def loc_228 : location_info := LocationInfo file_0 127 118 127 121
  def loc_229 : location_info := LocationInfo file_0 127 124 127 142
  def loc_230 : location_info := LocationInfo file_0 127 124 127 128
  def loc_231 : location_info := LocationInfo file_0 127 124 127 128
  def loc_232 : location_info := LocationInfo file_0 127 132 127 142
  def loc_233 : location_info := LocationInfo file_0 127 133 127 135
  def loc_234 : location_info := LocationInfo file_0 127 138 127 141
  def loc_235 : location_info := LocationInfo file_0 127 78 127 80
  def loc_236 : location_info := LocationInfo file_0 127 78 127 87
  def loc_237 : location_info := LocationInfo file_0 127 78 127 87
  def loc_238 : location_info := LocationInfo file_0 127 78 127 80
  def loc_239 : location_info := LocationInfo file_0 127 84 127 86
  def loc_240 : location_info := LocationInfo file_0 127 84 127 86
  def loc_241 : location_info := LocationInfo file_0 127 19 127 21
  def loc_242 : location_info := LocationInfo file_0 127 19 127 77
  def loc_243 : location_info := LocationInfo file_0 127 19 127 77
  def loc_244 : location_info := LocationInfo file_0 127 19 127 21
  def loc_245 : location_info := LocationInfo file_0 127 25 127 76
  def loc_246 : location_info := LocationInfo file_0 127 26 127 38
  def loc_247 : location_info := LocationInfo file_0 127 26 127 30
  def loc_248 : location_info := LocationInfo file_0 127 26 127 30
  def loc_249 : location_info := LocationInfo file_0 127 34 127 38
  def loc_250 : location_info := LocationInfo file_0 127 41 127 75
  def loc_251 : location_info := LocationInfo file_0 127 41 127 60
  def loc_252 : location_info := LocationInfo file_0 127 42 127 46
  def loc_253 : location_info := LocationInfo file_0 127 42 127 46
  def loc_254 : location_info := LocationInfo file_0 127 49 127 59
  def loc_255 : location_info := LocationInfo file_0 127 64 127 75
  def loc_256 : location_info := LocationInfo file_0 127 65 127 67
  def loc_257 : location_info := LocationInfo file_0 127 70 127 74
  def loc_258 : location_info := LocationInfo file_0 127 9 127 11
  def loc_259 : location_info := LocationInfo file_0 127 9 127 18
  def loc_260 : location_info := LocationInfo file_0 127 9 127 18
  def loc_261 : location_info := LocationInfo file_0 127 9 127 11
  def loc_262 : location_info := LocationInfo file_0 127 15 127 17
  def loc_263 : location_info := LocationInfo file_0 127 15 127 17
  def loc_264 : location_info := LocationInfo file_0 127 306 127 307
  def loc_265 : location_info := LocationInfo file_0 119 44 124 5
  def loc_266 : location_info := LocationInfo file_0 123 8 123 136
  def loc_267 : location_info := LocationInfo file_0 119 4 124 5
  def loc_268 : location_info := LocationInfo file_0 119 39 119 42
  def loc_269 : location_info := LocationInfo file_0 119 39 119 40
  def loc_271 : location_info := LocationInfo file_0 123 11 123 125
  def loc_272 : location_info := LocationInfo file_0 123 13 123 27
  def loc_273 : location_info := LocationInfo file_0 123 28 123 42
  def loc_274 : location_info := LocationInfo file_0 123 43 123 52
  def loc_275 : location_info := LocationInfo file_0 123 53 123 108
  def loc_276 : location_info := LocationInfo file_0 123 109 123 123
  def loc_277 : location_info := LocationInfo file_0 123 109 123 111
  def loc_278 : location_info := LocationInfo file_0 123 109 123 123
  def loc_279 : location_info := LocationInfo file_0 123 109 123 123
  def loc_280 : location_info := LocationInfo file_0 123 109 123 111
  def loc_281 : location_info := LocationInfo file_0 123 115 123 122
  def loc_282 : location_info := LocationInfo file_0 123 115 123 117
  def loc_283 : location_info := LocationInfo file_0 123 115 123 117
  def loc_284 : location_info := LocationInfo file_0 123 121 123 122
  def loc_285 : location_info := LocationInfo file_0 123 53 123 55
  def loc_286 : location_info := LocationInfo file_0 123 58 123 107
  def loc_287 : location_info := LocationInfo file_0 123 59 123 70
  def loc_288 : location_info := LocationInfo file_0 123 59 123 63
  def loc_289 : location_info := LocationInfo file_0 123 59 123 63
  def loc_290 : location_info := LocationInfo file_0 123 67 123 70
  def loc_291 : location_info := LocationInfo file_0 123 73 123 106
  def loc_292 : location_info := LocationInfo file_0 123 73 123 92
  def loc_293 : location_info := LocationInfo file_0 123 74 123 78
  def loc_294 : location_info := LocationInfo file_0 123 74 123 78
  def loc_295 : location_info := LocationInfo file_0 123 81 123 91
  def loc_296 : location_info := LocationInfo file_0 123 96 123 106
  def loc_297 : location_info := LocationInfo file_0 123 97 123 99
  def loc_298 : location_info := LocationInfo file_0 123 102 123 105
  def loc_299 : location_info := LocationInfo file_0 123 43 123 45
  def loc_300 : location_info := LocationInfo file_0 123 43 123 52
  def loc_301 : location_info := LocationInfo file_0 123 43 123 52
  def loc_302 : location_info := LocationInfo file_0 123 43 123 45
  def loc_303 : location_info := LocationInfo file_0 123 49 123 51
  def loc_304 : location_info := LocationInfo file_0 123 49 123 51
  def loc_305 : location_info := LocationInfo file_0 123 28 123 30
  def loc_306 : location_info := LocationInfo file_0 123 28 123 42
  def loc_307 : location_info := LocationInfo file_0 123 28 123 42
  def loc_308 : location_info := LocationInfo file_0 123 28 123 30
  def loc_309 : location_info := LocationInfo file_0 123 34 123 41
  def loc_310 : location_info := LocationInfo file_0 123 34 123 36
  def loc_311 : location_info := LocationInfo file_0 123 34 123 36
  def loc_312 : location_info := LocationInfo file_0 123 40 123 41
  def loc_313 : location_info := LocationInfo file_0 123 13 123 15
  def loc_314 : location_info := LocationInfo file_0 123 13 123 27
  def loc_315 : location_info := LocationInfo file_0 123 13 123 27
  def loc_316 : location_info := LocationInfo file_0 123 13 123 15
  def loc_317 : location_info := LocationInfo file_0 123 19 123 26
  def loc_318 : location_info := LocationInfo file_0 123 19 123 26
  def loc_319 : location_info := LocationInfo file_0 123 19 123 26
  def loc_320 : location_info := LocationInfo file_0 123 19 123 23
  def loc_321 : location_info := LocationInfo file_0 123 19 123 23
  def loc_322 : location_info := LocationInfo file_0 123 24 123 25
  def loc_323 : location_info := LocationInfo file_0 123 24 123 25
  def loc_324 : location_info := LocationInfo file_0 123 133 123 134
  def loc_325 : location_info := LocationInfo file_0 119 16 119 37
  def loc_326 : location_info := LocationInfo file_0 119 16 119 26
  def loc_327 : location_info := LocationInfo file_0 119 16 119 17
  def loc_328 : location_info := LocationInfo file_0 119 16 119 17
  def loc_329 : location_info := LocationInfo file_0 119 20 119 26
  def loc_330 : location_info := LocationInfo file_0 119 20 119 26
  def loc_331 : location_info := LocationInfo file_0 119 30 119 37
  def loc_332 : location_info := LocationInfo file_0 119 30 119 37
  def loc_333 : location_info := LocationInfo file_0 119 30 119 37
  def loc_334 : location_info := LocationInfo file_0 119 30 119 34
  def loc_335 : location_info := LocationInfo file_0 119 30 119 34
  def loc_336 : location_info := LocationInfo file_0 119 35 119 36
  def loc_337 : location_info := LocationInfo file_0 119 35 119 36
  def loc_338 : location_info := LocationInfo file_0 119 9 119 10
  def loc_339 : location_info := LocationInfo file_0 119 13 119 14
  def loc_341 : location_info := LocationInfo file_0 114 7 114 92
  def loc_342 : location_info := LocationInfo file_0 114 9 114 28
  def loc_343 : location_info := LocationInfo file_0 114 29 114 90
  def loc_344 : location_info := LocationInfo file_0 114 29 114 31
  def loc_345 : location_info := LocationInfo file_0 114 34 114 89
  def loc_346 : location_info := LocationInfo file_0 114 35 114 49
  def loc_347 : location_info := LocationInfo file_0 114 35 114 41
  def loc_348 : location_info := LocationInfo file_0 114 35 114 41
  def loc_349 : location_info := LocationInfo file_0 114 45 114 49
  def loc_350 : location_info := LocationInfo file_0 114 52 114 88
  def loc_351 : location_info := LocationInfo file_0 114 52 114 73
  def loc_352 : location_info := LocationInfo file_0 114 53 114 59
  def loc_353 : location_info := LocationInfo file_0 114 53 114 59
  def loc_354 : location_info := LocationInfo file_0 114 62 114 72
  def loc_355 : location_info := LocationInfo file_0 114 77 114 88
  def loc_356 : location_info := LocationInfo file_0 114 78 114 80
  def loc_357 : location_info := LocationInfo file_0 114 83 114 87
  def loc_358 : location_info := LocationInfo file_0 114 9 114 11
  def loc_359 : location_info := LocationInfo file_0 114 14 114 27
  def loc_360 : location_info := LocationInfo file_0 114 14 114 18
  def loc_361 : location_info := LocationInfo file_0 114 14 114 18
  def loc_362 : location_info := LocationInfo file_0 114 21 114 27
  def loc_363 : location_info := LocationInfo file_0 114 100 114 101

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [xmlDictCombineHash]. -/
  def impl_xmlDictCombineHash : function := {
    f_args := [
      ("v1", it_layout u32),
      ("v2", it_layout u32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_28 ("v1") <-{ IntOp u32 }
          LocInfoE loc_29 ((LocInfoE loc_30 (use{IntOp u32} (LocInfoE loc_31 ("v1")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_32 (use{IntOp u32} (LocInfoE loc_33 ("v2"))))) ;
        locinfo: loc_3 ;
        LocInfoE loc_11 ("v1") <-{ IntOp u32 }
          LocInfoE loc_12 ((LocInfoE loc_13 (use{IntOp u32} (LocInfoE loc_14 ("v1")))) +{IntOp u32, IntOp u32} (LocInfoE loc_15 ((LocInfoE loc_16 ((LocInfoE loc_17 (use{IntOp u32} (LocInfoE loc_18 ("v2")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_19 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_19 (i2v 5 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_20 ((LocInfoE loc_21 ((LocInfoE loc_22 (use{IntOp u32} (LocInfoE loc_23 ("v2")))) &{IntOp u32, IntOp u32} (LocInfoE loc_24 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_24 (i2v 2147483647 i32)))))) >>{IntOp u32, IntOp u32} (LocInfoE loc_25 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_25 ((LocInfoE loc_26 (i2v 31 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_27 (i2v 5 i32))))))))))) ;
        locinfo: loc_4 ;
        Return (LocInfoE loc_5 ((LocInfoE loc_6 ((LocInfoE loc_7 (use{IntOp u32} (LocInfoE loc_8 ("v1")))) &{IntOp u32, IntOp u32} (LocInfoE loc_9 (i2v 4294967295 u32)))) |{IntOp u32, IntOp u32} (LocInfoE loc_10 (i2v 2147483648 u32))))
      ]> ∅
    )
  }

  /- Definition of function [xoroshiro64ss]. -/
  def impl_xoroshiro64ss : function := {
    f_args := [
      ("s", void*)
    ],
    f_local_vars := [
      ("result", it_layout u32),
      ("s0", it_layout u32),
      ("s1", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "s0" <-{ IntOp u32 }
          LocInfoE loc_126 (use{IntOp u32} (LocInfoE loc_128 ((LocInfoE loc_129 (!{PtrOp} (LocInfoE loc_130 ("s")))) at_offset{it_layout u32, PtrOp, IntOp i32} (LocInfoE loc_131 (i2v 0 i32))))) ;
        "s1" <-{ IntOp u32 }
          LocInfoE loc_118 (use{IntOp u32} (LocInfoE loc_120 ((LocInfoE loc_121 (!{PtrOp} (LocInfoE loc_122 ("s")))) at_offset{it_layout u32, PtrOp, IntOp i32} (LocInfoE loc_123 (i2v 1 i32))))) ;
        "result" <-{ IntOp u32 }
          LocInfoE loc_97 ((LocInfoE loc_98 ((LocInfoE loc_99 ((LocInfoE loc_100 ((LocInfoE loc_101 (use{IntOp u32} (LocInfoE loc_102 ("s0")))) ×{IntOp u32, IntOp u32} (LocInfoE loc_103 (i2v 2654435771 u32)))) <<{IntOp u32, IntOp u32} (LocInfoE loc_104 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_104 (i2v 5 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_105 ((LocInfoE loc_106 ((LocInfoE loc_107 ((LocInfoE loc_108 (use{IntOp u32} (LocInfoE loc_109 ("s0")))) ×{IntOp u32, IntOp u32} (LocInfoE loc_110 (i2v 2654435771 u32)))) &{IntOp u32, IntOp u32} (LocInfoE loc_111 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_112 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_112 ((LocInfoE loc_113 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_114 (i2v 5 i32)))))))))) ×{IntOp u32, IntOp u32} (LocInfoE loc_115 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_115 (i2v 5 i32))))) ;
        locinfo: loc_39 ;
        LocInfoE loc_91 ("s1") <-{ IntOp u32 }
          LocInfoE loc_92 ((LocInfoE loc_93 (use{IntOp u32} (LocInfoE loc_94 ("s1")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_95 (use{IntOp u32} (LocInfoE loc_96 ("s0"))))) ;
        locinfo: loc_40 ;
        LocInfoE loc_66 ((LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_68 ("s")))) at_offset{it_layout u32, PtrOp, IntOp i32} (LocInfoE loc_69 (i2v 0 i32))) <-{ IntOp u32 }
          LocInfoE loc_70 ((LocInfoE loc_71 ((LocInfoE loc_72 ((LocInfoE loc_73 ((LocInfoE loc_74 (use{IntOp u32} (LocInfoE loc_75 ("s0")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_76 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_76 (i2v 26 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_77 ((LocInfoE loc_78 ((LocInfoE loc_79 (use{IntOp u32} (LocInfoE loc_80 ("s0")))) &{IntOp u32, IntOp u32} (LocInfoE loc_81 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_82 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_82 ((LocInfoE loc_83 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_84 (i2v 26 i32)))))))))) ^{IntOp u32, IntOp u32} (LocInfoE loc_85 (use{IntOp u32} (LocInfoE loc_86 ("s1")))))) ^{IntOp u32, IntOp u32} (LocInfoE loc_87 ((LocInfoE loc_88 (use{IntOp u32} (LocInfoE loc_89 ("s1")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_90 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_90 (i2v 9 i32))))))) ;
        locinfo: loc_41 ;
        LocInfoE loc_48 ((LocInfoE loc_49 (!{PtrOp} (LocInfoE loc_50 ("s")))) at_offset{it_layout u32, PtrOp, IntOp i32} (LocInfoE loc_51 (i2v 1 i32))) <-{ IntOp u32 }
          LocInfoE loc_52 ((LocInfoE loc_53 ((LocInfoE loc_54 (use{IntOp u32} (LocInfoE loc_55 ("s1")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_56 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_56 (i2v 13 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_57 ((LocInfoE loc_58 ((LocInfoE loc_59 (use{IntOp u32} (LocInfoE loc_60 ("s1")))) &{IntOp u32, IntOp u32} (LocInfoE loc_61 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_62 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_62 ((LocInfoE loc_63 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_64 (i2v 13 i32))))))))) ;
        locinfo: loc_42 ;
        Return (LocInfoE loc_43 ((LocInfoE loc_44 (use{IntOp u32} (LocInfoE loc_45 ("result")))) &{IntOp u32, IntOp u32} (LocInfoE loc_46 (i2v 4294967295 u32))))
      ]> ∅
    )
  }

  /- Definition of function [xmlDictHashName]. -/
  def impl_xmlDictHashName : function := {
    f_args := [
      ("seed", it_layout u32),
      ("data", void*),
      ("maxLen", it_layout size_t),
      ("plen", void*)
    ],
    f_local_vars := [
      ("i", it_layout size_t),
      ("h2", it_layout u32),
      ("h1", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_138 ;
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_363 ;
        if{IntOp i32, none}: LocInfoE loc_363 (i2v 0 i32)
        then
        locinfo: loc_138 ;
          Goto "#2"
        else
        locinfo: loc_140 ;
          Goto "#3"
      ]> (
      <[ "#10" :=
        locinfo: loc_324 ;
        if{IntOp i32, none}: LocInfoE loc_324 (i2v 0 i32)
        then
        locinfo: loc_266 ;
          Goto "#11"
        else
        locinfo: loc_267 ;
          Goto "#12"
      ]> (
      <[ "#11" :=
        locinfo: loc_272 ;
        LocInfoE loc_313 ("h1") <-{ IntOp u32 }
          LocInfoE loc_314 ((LocInfoE loc_315 (use{IntOp u32} (LocInfoE loc_316 ("h1")))) +{IntOp u32, IntOp u32} (LocInfoE loc_317 (UnOp (CastOp <| IntOp u32) (IntOp u8) (LocInfoE loc_317 (use{IntOp u8} (LocInfoE loc_319 ((LocInfoE loc_320 (!{PtrOp} (LocInfoE loc_321 ("data")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_322 (use{IntOp size_t} (LocInfoE loc_323 ("i"))))))))))) ;
        locinfo: loc_273 ;
        LocInfoE loc_305 ("h1") <-{ IntOp u32 }
          LocInfoE loc_306 ((LocInfoE loc_307 (use{IntOp u32} (LocInfoE loc_308 ("h1")))) +{IntOp u32, IntOp u32} (LocInfoE loc_309 ((LocInfoE loc_310 (use{IntOp u32} (LocInfoE loc_311 ("h1")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_312 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_312 (i2v 3 i32))))))) ;
        locinfo: loc_274 ;
        LocInfoE loc_299 ("h2") <-{ IntOp u32 }
          LocInfoE loc_300 ((LocInfoE loc_301 (use{IntOp u32} (LocInfoE loc_302 ("h2")))) +{IntOp u32, IntOp u32} (LocInfoE loc_303 (use{IntOp u32} (LocInfoE loc_304 ("h1"))))) ;
        locinfo: loc_275 ;
        LocInfoE loc_285 ("h2") <-{ IntOp u32 }
          LocInfoE loc_286 ((LocInfoE loc_287 ((LocInfoE loc_288 (use{IntOp u32} (LocInfoE loc_289 ("h2")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_290 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_290 (i2v 7 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_291 ((LocInfoE loc_292 ((LocInfoE loc_293 (use{IntOp u32} (LocInfoE loc_294 ("h2")))) &{IntOp u32, IntOp u32} (LocInfoE loc_295 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_296 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_296 ((LocInfoE loc_297 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_298 (i2v 7 i32))))))))) ;
        locinfo: loc_276 ;
        LocInfoE loc_277 ("h2") <-{ IntOp u32 }
          LocInfoE loc_278 ((LocInfoE loc_279 (use{IntOp u32} (LocInfoE loc_280 ("h2")))) +{IntOp u32, IntOp u32} (LocInfoE loc_281 ((LocInfoE loc_282 (use{IntOp u32} (LocInfoE loc_283 ("h2")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_284 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_284 (i2v 2 i32))))))) ;
        Goto "#10"
      ]> (
      <[ "#12" :=
        locinfo: loc_267 ;
        Goto "__cerb_continue1"
      ]> (
      <[ "#2" :=
        locinfo: loc_342 ;
        LocInfoE loc_358 ("h1") <-{ IntOp u32 }
          LocInfoE loc_359 ((LocInfoE loc_360 (use{IntOp u32} (LocInfoE loc_361 ("seed")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_362 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_362 (i2v 15104 i32))))) ;
        locinfo: loc_343 ;
        LocInfoE loc_344 ("h2") <-{ IntOp u32 }
          LocInfoE loc_345 ((LocInfoE loc_346 ((LocInfoE loc_347 (use{IntOp u32} (LocInfoE loc_348 ("seed")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_349 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_349 (i2v 15 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_350 ((LocInfoE loc_351 ((LocInfoE loc_352 (use{IntOp u32} (LocInfoE loc_353 ("seed")))) &{IntOp u32, IntOp u32} (LocInfoE loc_354 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_355 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_355 ((LocInfoE loc_356 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_357 (i2v 15 i32))))))))) ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_140 ;
        LocInfoE loc_338 ("i") <-{ IntOp size_t }
          LocInfoE loc_339 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_339 (i2v 0 i32))) ;
        locinfo: loc_141 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_325 ;
        if{IntOp i32, none}: LocInfoE loc_325 ((LocInfoE loc_326 ((LocInfoE loc_327 (use{IntOp size_t} (LocInfoE loc_328 ("i")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_329 (use{IntOp size_t} (LocInfoE loc_330 ("maxLen")))))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_331 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_331 (use{IntOp u8} (LocInfoE loc_333 ((LocInfoE loc_334 (!{PtrOp} (LocInfoE loc_335 ("data")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_336 (use{IntOp size_t} (LocInfoE loc_337 ("i")))))))))))
        then
        locinfo: loc_266 ;
          Goto "#5"
        else
        locinfo: loc_142 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_266 ;
        Goto "#11"
      ]> (
      <[ "#6" :=
        locinfo: loc_142 ;
        Goto "#8"
      ]> (
      <[ "#7" :=
        locinfo: loc_264 ;
        if{IntOp i32, none}: LocInfoE loc_264 (i2v 0 i32)
        then
        locinfo: loc_142 ;
          Goto "#8"
        else
        locinfo: loc_143 ;
          Goto "#9"
      ]> (
      <[ "#8" :=
        locinfo: loc_158 ;
        LocInfoE loc_258 ("h1") <-{ IntOp u32 }
          LocInfoE loc_259 ((LocInfoE loc_260 (use{IntOp u32} (LocInfoE loc_261 ("h1")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_262 (use{IntOp u32} (LocInfoE loc_263 ("h2"))))) ;
        locinfo: loc_159 ;
        LocInfoE loc_241 ("h1") <-{ IntOp u32 }
          LocInfoE loc_242 ((LocInfoE loc_243 (use{IntOp u32} (LocInfoE loc_244 ("h1")))) +{IntOp u32, IntOp u32} (LocInfoE loc_245 ((LocInfoE loc_246 ((LocInfoE loc_247 (use{IntOp u32} (LocInfoE loc_248 ("h2")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_249 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_249 (i2v 14 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_250 ((LocInfoE loc_251 ((LocInfoE loc_252 (use{IntOp u32} (LocInfoE loc_253 ("h2")))) &{IntOp u32, IntOp u32} (LocInfoE loc_254 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_255 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_255 ((LocInfoE loc_256 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_257 (i2v 14 i32))))))))))) ;
        locinfo: loc_160 ;
        LocInfoE loc_235 ("h2") <-{ IntOp u32 }
          LocInfoE loc_236 ((LocInfoE loc_237 (use{IntOp u32} (LocInfoE loc_238 ("h2")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_239 (use{IntOp u32} (LocInfoE loc_240 ("h1"))))) ;
        locinfo: loc_161 ;
        LocInfoE loc_218 ("h2") <-{ IntOp u32 }
          LocInfoE loc_219 ((LocInfoE loc_220 (use{IntOp u32} (LocInfoE loc_221 ("h2")))) +{IntOp u32, IntOp u32} (LocInfoE loc_222 ((LocInfoE loc_223 ((LocInfoE loc_224 ((LocInfoE loc_225 (use{IntOp u32} (LocInfoE loc_226 ("h1")))) &{IntOp u32, IntOp u32} (LocInfoE loc_227 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_228 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_228 (i2v 6 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_229 ((LocInfoE loc_230 (use{IntOp u32} (LocInfoE loc_231 ("h1")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_232 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_232 ((LocInfoE loc_233 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_234 (i2v 6 i32))))))))))) ;
        locinfo: loc_162 ;
        LocInfoE loc_212 ("h1") <-{ IntOp u32 }
          LocInfoE loc_213 ((LocInfoE loc_214 (use{IntOp u32} (LocInfoE loc_215 ("h1")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_216 (use{IntOp u32} (LocInfoE loc_217 ("h2"))))) ;
        locinfo: loc_163 ;
        LocInfoE loc_195 ("h1") <-{ IntOp u32 }
          LocInfoE loc_196 ((LocInfoE loc_197 (use{IntOp u32} (LocInfoE loc_198 ("h1")))) +{IntOp u32, IntOp u32} (LocInfoE loc_199 ((LocInfoE loc_200 ((LocInfoE loc_201 (use{IntOp u32} (LocInfoE loc_202 ("h2")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_203 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_203 (i2v 5 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_204 ((LocInfoE loc_205 ((LocInfoE loc_206 (use{IntOp u32} (LocInfoE loc_207 ("h2")))) &{IntOp u32, IntOp u32} (LocInfoE loc_208 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_209 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_209 ((LocInfoE loc_210 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_211 (i2v 5 i32))))))))))) ;
        locinfo: loc_164 ;
        LocInfoE loc_189 ("h2") <-{ IntOp u32 }
          LocInfoE loc_190 ((LocInfoE loc_191 (use{IntOp u32} (LocInfoE loc_192 ("h2")))) ^{IntOp u32, IntOp u32} (LocInfoE loc_193 (use{IntOp u32} (LocInfoE loc_194 ("h1"))))) ;
        locinfo: loc_165 ;
        LocInfoE loc_172 ("h2") <-{ IntOp u32 }
          LocInfoE loc_173 ((LocInfoE loc_174 (use{IntOp u32} (LocInfoE loc_175 ("h2")))) +{IntOp u32, IntOp u32} (LocInfoE loc_176 ((LocInfoE loc_177 ((LocInfoE loc_178 ((LocInfoE loc_179 (use{IntOp u32} (LocInfoE loc_180 ("h1")))) &{IntOp u32, IntOp u32} (LocInfoE loc_181 (i2v 4294967295 u32)))) >>{IntOp u32, IntOp u32} (LocInfoE loc_182 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_182 (i2v 8 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_183 ((LocInfoE loc_184 (use{IntOp u32} (LocInfoE loc_185 ("h1")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_186 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_186 ((LocInfoE loc_187 (i2v 32 i32)) -{IntOp i32, IntOp i32} (LocInfoE loc_188 (i2v 8 i32))))))))))) ;
        locinfo: loc_166 ;
        LocInfoE loc_167 ("h2") <-{ IntOp u32 }
          LocInfoE loc_168 ((LocInfoE loc_169 (use{IntOp u32} (LocInfoE loc_170 ("h2")))) &{IntOp u32, IntOp u32} (LocInfoE loc_171 (i2v 4294967295 u32))) ;
        Goto "#7"
      ]> (
      <[ "#9" :=
        locinfo: loc_143 ;
        LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_153 ("plen"))) <-{ IntOp size_t }
          LocInfoE loc_154 (use{IntOp size_t} (LocInfoE loc_155 ("i"))) ;
        locinfo: loc_144 ;
        Return (LocInfoE loc_145 ((LocInfoE loc_146 (use{IntOp u32} (LocInfoE loc_147 ("h2")))) |{IntOp u32, IntOp u32} (LocInfoE loc_148 ((LocInfoE loc_149 (i2v 1 u32)) <<{IntOp u32, IntOp u32} (LocInfoE loc_150 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_150 (i2v 31 i32))))))))
      ]> (
      <[ "__cerb_continue1" :=
        locinfo: loc_268 ;
        LocInfoE loc_269 ("i") <-{ IntOp size_t }
          LocInfoE loc_268 ((LocInfoE loc_268 (use{IntOp size_t} (LocInfoE loc_269 ("i")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_268 (i2v 1 size_t))) ;
        locinfo: loc_141 ;
        Goto "#4"
      ]> ∅)))))))))))))
    )
  }
end code
end RefinedCExamples.libxml2.surface.dict_hash.generated_code
