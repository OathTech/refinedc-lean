import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.mpool.generated_code
/- Generated from [examples/mpool.c]. -/
/- The source is under the Apache License 2.0 (Copyright 2018 The Hafnium Authors): see RefinedCExamples/examples/LICENSE.md and docs/licenses/Apache-2.0.txt. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/mpool.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 247 2 247 28
  def loc_12 : location_info := LocationInfo file_1 249 2 249 19
  def loc_13 : location_info := LocationInfo file_1 249 19 249 27
  def loc_14 : location_info := LocationInfo file_1 252 2 254 3
  def loc_15 : location_info := LocationInfo file_1 256 2 256 16
  def loc_16 : location_info := LocationInfo file_1 257 2 257 21
  def loc_17 : location_info := LocationInfo file_1 259 2 259 20
  def loc_18 : location_info := LocationInfo file_1 260 2 260 40
  def loc_19 : location_info := LocationInfo file_1 260 40 260 23
  def loc_20 : location_info := LocationInfo file_1 261 2 261 43
  def loc_21 : location_info := LocationInfo file_1 262 2 262 31
  def loc_22 : location_info := LocationInfo file_1 263 2 263 22
  def loc_23 : location_info := LocationInfo file_1 265 2 265 11
  def loc_24 : location_info := LocationInfo file_1 265 9 265 10
  def loc_25 : location_info := LocationInfo file_1 263 2 263 11
  def loc_26 : location_info := LocationInfo file_1 263 2 263 11
  def loc_27 : location_info := LocationInfo file_1 263 12 263 20
  def loc_28 : location_info := LocationInfo file_1 263 13 263 20
  def loc_29 : location_info := LocationInfo file_1 263 13 263 14
  def loc_30 : location_info := LocationInfo file_1 263 13 263 14
  def loc_31 : location_info := LocationInfo file_1 262 2 262 22
  def loc_32 : location_info := LocationInfo file_1 262 2 262 11
  def loc_33 : location_info := LocationInfo file_1 262 2 262 3
  def loc_34 : location_info := LocationInfo file_1 262 2 262 3
  def loc_35 : location_info := LocationInfo file_1 262 25 262 30
  def loc_36 : location_info := LocationInfo file_1 262 25 262 30
  def loc_37 : location_info := LocationInfo file_1 261 2 261 19
  def loc_38 : location_info := LocationInfo file_1 261 2 261 7
  def loc_39 : location_info := LocationInfo file_1 261 2 261 7
  def loc_40 : location_info := LocationInfo file_1 261 22 261 42
  def loc_41 : location_info := LocationInfo file_1 261 22 261 42
  def loc_42 : location_info := LocationInfo file_1 261 22 261 31
  def loc_43 : location_info := LocationInfo file_1 261 22 261 23
  def loc_44 : location_info := LocationInfo file_1 261 22 261 23
  def loc_45 : location_info := LocationInfo file_1 260 27 260 39
  def loc_46 : location_info := LocationInfo file_1 260 28 260 39
  def loc_47 : location_info := LocationInfo file_1 260 29 260 30
  def loc_48 : location_info := LocationInfo file_1 260 29 260 30
  def loc_49 : location_info := LocationInfo file_1 259 2 259 9
  def loc_50 : location_info := LocationInfo file_1 259 2 259 9
  def loc_51 : location_info := LocationInfo file_1 259 10 259 18
  def loc_52 : location_info := LocationInfo file_1 259 11 259 18
  def loc_53 : location_info := LocationInfo file_1 259 11 259 12
  def loc_54 : location_info := LocationInfo file_1 259 11 259 12
  def loc_55 : location_info := LocationInfo file_1 257 2 257 13
  def loc_56 : location_info := LocationInfo file_1 257 2 257 7
  def loc_57 : location_info := LocationInfo file_1 257 2 257 7
  def loc_58 : location_info := LocationInfo file_1 257 16 257 20
  def loc_59 : location_info := LocationInfo file_1 257 16 257 20
  def loc_60 : location_info := LocationInfo file_1 256 2 256 7
  def loc_61 : location_info := LocationInfo file_1 256 10 256 15
  def loc_62 : location_info := LocationInfo file_1 256 10 256 15
  def loc_63 : location_info := LocationInfo file_1 252 26 254 3
  def loc_64 : location_info := LocationInfo file_1 253 4 253 13
  def loc_65 : location_info := LocationInfo file_1 253 11 253 12
  def loc_66 : location_info := LocationInfo file_1 252 2 254 3
  def loc_67 : location_info := LocationInfo file_1 252 6 252 24
  def loc_68 : location_info := LocationInfo file_1 252 6 252 10
  def loc_69 : location_info := LocationInfo file_1 252 6 252 10
  def loc_70 : location_info := LocationInfo file_1 252 14 252 24
  def loc_71 : location_info := LocationInfo file_1 252 23 252 24
  def loc_72 : location_info := LocationInfo file_1 249 2 249 18
  def loc_73 : location_info := LocationInfo file_1 249 3 249 18
  def loc_74 : location_info := LocationInfo file_1 249 4 249 5
  def loc_75 : location_info := LocationInfo file_1 249 4 249 5
  def loc_78 : location_info := LocationInfo file_1 361 2 361 30
  def loc_79 : location_info := LocationInfo file_1 364 2 364 20
  def loc_80 : location_info := LocationInfo file_1 365 2 365 40
  def loc_81 : location_info := LocationInfo file_1 365 40 365 23
  def loc_82 : location_info := LocationInfo file_1 366 2 366 33
  def loc_83 : location_info := LocationInfo file_1 367 2 367 27
  def loc_84 : location_info := LocationInfo file_1 368 2 368 22
  def loc_85 : location_info := LocationInfo file_1 368 2 368 11
  def loc_86 : location_info := LocationInfo file_1 368 2 368 11
  def loc_87 : location_info := LocationInfo file_1 368 12 368 20
  def loc_88 : location_info := LocationInfo file_1 368 13 368 20
  def loc_89 : location_info := LocationInfo file_1 368 13 368 14
  def loc_90 : location_info := LocationInfo file_1 368 13 368 14
  def loc_91 : location_info := LocationInfo file_1 367 2 367 22
  def loc_92 : location_info := LocationInfo file_1 367 2 367 11
  def loc_93 : location_info := LocationInfo file_1 367 2 367 3
  def loc_94 : location_info := LocationInfo file_1 367 2 367 3
  def loc_95 : location_info := LocationInfo file_1 367 25 367 26
  def loc_96 : location_info := LocationInfo file_1 367 25 367 26
  def loc_97 : location_info := LocationInfo file_1 366 2 366 9
  def loc_98 : location_info := LocationInfo file_1 366 2 366 3
  def loc_99 : location_info := LocationInfo file_1 366 2 366 3
  def loc_100 : location_info := LocationInfo file_1 366 12 366 32
  def loc_101 : location_info := LocationInfo file_1 366 12 366 32
  def loc_102 : location_info := LocationInfo file_1 366 12 366 21
  def loc_103 : location_info := LocationInfo file_1 366 12 366 13
  def loc_104 : location_info := LocationInfo file_1 366 12 366 13
  def loc_105 : location_info := LocationInfo file_1 365 27 365 39
  def loc_106 : location_info := LocationInfo file_1 365 28 365 39
  def loc_107 : location_info := LocationInfo file_1 365 29 365 30
  def loc_108 : location_info := LocationInfo file_1 365 29 365 30
  def loc_109 : location_info := LocationInfo file_1 364 2 364 9
  def loc_110 : location_info := LocationInfo file_1 364 2 364 9
  def loc_111 : location_info := LocationInfo file_1 364 10 364 18
  def loc_112 : location_info := LocationInfo file_1 364 11 364 18
  def loc_113 : location_info := LocationInfo file_1 364 11 364 12
  def loc_114 : location_info := LocationInfo file_1 364 11 364 12
  def loc_115 : location_info := LocationInfo file_1 361 26 361 29
  def loc_116 : location_info := LocationInfo file_1 361 26 361 29
  def loc_121 : location_info := LocationInfo file_1 136 2 136 29
  def loc_122 : location_info := LocationInfo file_1 137 2 137 40
  def loc_123 : location_info := LocationInfo file_1 138 2 138 40
  def loc_124 : location_info := LocationInfo file_1 139 2 139 31
  def loc_125 : location_info := LocationInfo file_1 140 2 140 20
  def loc_126 : location_info := LocationInfo file_1 140 2 140 9
  def loc_127 : location_info := LocationInfo file_1 140 2 140 9
  def loc_128 : location_info := LocationInfo file_1 140 10 140 18
  def loc_129 : location_info := LocationInfo file_1 140 11 140 18
  def loc_130 : location_info := LocationInfo file_1 140 11 140 12
  def loc_131 : location_info := LocationInfo file_1 140 11 140 12
  def loc_132 : location_info := LocationInfo file_1 139 2 139 13
  def loc_133 : location_info := LocationInfo file_1 139 2 139 3
  def loc_134 : location_info := LocationInfo file_1 139 2 139 3
  def loc_135 : location_info := LocationInfo file_1 139 16 139 30
  def loc_136 : location_info := LocationInfo file_1 138 2 138 22
  def loc_137 : location_info := LocationInfo file_1 138 2 138 11
  def loc_138 : location_info := LocationInfo file_1 138 2 138 3
  def loc_139 : location_info := LocationInfo file_1 138 2 138 3
  def loc_140 : location_info := LocationInfo file_1 138 25 138 39
  def loc_141 : location_info := LocationInfo file_1 137 2 137 22
  def loc_142 : location_info := LocationInfo file_1 137 2 137 11
  def loc_143 : location_info := LocationInfo file_1 137 2 137 3
  def loc_144 : location_info := LocationInfo file_1 137 2 137 3
  def loc_145 : location_info := LocationInfo file_1 137 25 137 39
  def loc_146 : location_info := LocationInfo file_1 136 2 136 15
  def loc_147 : location_info := LocationInfo file_1 136 2 136 3
  def loc_148 : location_info := LocationInfo file_1 136 2 136 3
  def loc_149 : location_info := LocationInfo file_1 136 18 136 28
  def loc_150 : location_info := LocationInfo file_1 136 18 136 28
  def loc_153 : location_info := LocationInfo file_1 155 2 155 34
  def loc_154 : location_info := LocationInfo file_1 157 2 157 23
  def loc_155 : location_info := LocationInfo file_1 158 2 158 43
  def loc_156 : location_info := LocationInfo file_1 158 43 158 26
  def loc_157 : location_info := LocationInfo file_1 160 2 160 49
  def loc_158 : location_info := LocationInfo file_1 161 2 161 49
  def loc_159 : location_info := LocationInfo file_1 162 2 162 31
  def loc_160 : location_info := LocationInfo file_1 164 2 164 43
  def loc_161 : location_info := LocationInfo file_1 165 2 165 43
  def loc_162 : location_info := LocationInfo file_1 168 2 168 25
  def loc_163 : location_info := LocationInfo file_1 168 2 168 11
  def loc_164 : location_info := LocationInfo file_1 168 2 168 11
  def loc_165 : location_info := LocationInfo file_1 168 12 168 23
  def loc_166 : location_info := LocationInfo file_1 168 13 168 23
  def loc_167 : location_info := LocationInfo file_1 168 13 168 17
  def loc_168 : location_info := LocationInfo file_1 168 13 168 17
  def loc_169 : location_info := LocationInfo file_1 165 2 165 25
  def loc_170 : location_info := LocationInfo file_1 165 2 165 14
  def loc_171 : location_info := LocationInfo file_1 165 2 165 6
  def loc_172 : location_info := LocationInfo file_1 165 2 165 6
  def loc_173 : location_info := LocationInfo file_1 165 28 165 42
  def loc_174 : location_info := LocationInfo file_1 164 2 164 25
  def loc_175 : location_info := LocationInfo file_1 164 2 164 14
  def loc_176 : location_info := LocationInfo file_1 164 2 164 6
  def loc_177 : location_info := LocationInfo file_1 164 2 164 6
  def loc_178 : location_info := LocationInfo file_1 164 28 164 42
  def loc_179 : location_info := LocationInfo file_1 162 2 162 13
  def loc_180 : location_info := LocationInfo file_1 162 2 162 3
  def loc_181 : location_info := LocationInfo file_1 162 2 162 3
  def loc_182 : location_info := LocationInfo file_1 162 16 162 30
  def loc_183 : location_info := LocationInfo file_1 162 16 162 30
  def loc_184 : location_info := LocationInfo file_1 162 16 162 20
  def loc_185 : location_info := LocationInfo file_1 162 16 162 20
  def loc_186 : location_info := LocationInfo file_1 161 2 161 22
  def loc_187 : location_info := LocationInfo file_1 161 2 161 11
  def loc_188 : location_info := LocationInfo file_1 161 2 161 3
  def loc_189 : location_info := LocationInfo file_1 161 2 161 3
  def loc_190 : location_info := LocationInfo file_1 161 25 161 48
  def loc_191 : location_info := LocationInfo file_1 161 25 161 48
  def loc_192 : location_info := LocationInfo file_1 161 25 161 37
  def loc_193 : location_info := LocationInfo file_1 161 25 161 29
  def loc_194 : location_info := LocationInfo file_1 161 25 161 29
  def loc_195 : location_info := LocationInfo file_1 160 2 160 22
  def loc_196 : location_info := LocationInfo file_1 160 2 160 11
  def loc_197 : location_info := LocationInfo file_1 160 2 160 3
  def loc_198 : location_info := LocationInfo file_1 160 2 160 3
  def loc_199 : location_info := LocationInfo file_1 160 25 160 48
  def loc_200 : location_info := LocationInfo file_1 160 25 160 48
  def loc_201 : location_info := LocationInfo file_1 160 25 160 37
  def loc_202 : location_info := LocationInfo file_1 160 25 160 29
  def loc_203 : location_info := LocationInfo file_1 160 25 160 29
  def loc_204 : location_info := LocationInfo file_1 158 27 158 42
  def loc_205 : location_info := LocationInfo file_1 158 28 158 42
  def loc_206 : location_info := LocationInfo file_1 158 29 158 33
  def loc_207 : location_info := LocationInfo file_1 158 29 158 33
  def loc_208 : location_info := LocationInfo file_1 157 2 157 9
  def loc_209 : location_info := LocationInfo file_1 157 2 157 9
  def loc_210 : location_info := LocationInfo file_1 157 10 157 21
  def loc_211 : location_info := LocationInfo file_1 157 11 157 21
  def loc_212 : location_info := LocationInfo file_1 157 11 157 15
  def loc_213 : location_info := LocationInfo file_1 157 11 157 15
  def loc_214 : location_info := LocationInfo file_1 155 2 155 12
  def loc_215 : location_info := LocationInfo file_1 155 2 155 12
  def loc_216 : location_info := LocationInfo file_1 155 13 155 14
  def loc_217 : location_info := LocationInfo file_1 155 13 155 14
  def loc_218 : location_info := LocationInfo file_1 155 16 155 32
  def loc_219 : location_info := LocationInfo file_1 155 16 155 32
  def loc_220 : location_info := LocationInfo file_1 155 16 155 20
  def loc_221 : location_info := LocationInfo file_1 155 16 155 20
  def loc_224 : location_info := LocationInfo file_1 180 2 180 38
  def loc_225 : location_info := LocationInfo file_1 181 2 181 25
  def loc_226 : location_info := LocationInfo file_1 181 2 181 13
  def loc_227 : location_info := LocationInfo file_1 181 2 181 3
  def loc_228 : location_info := LocationInfo file_1 181 2 181 3
  def loc_229 : location_info := LocationInfo file_1 181 16 181 24
  def loc_230 : location_info := LocationInfo file_1 181 16 181 24
  def loc_231 : location_info := LocationInfo file_1 180 2 180 12
  def loc_232 : location_info := LocationInfo file_1 180 2 180 12
  def loc_233 : location_info := LocationInfo file_1 180 13 180 14
  def loc_234 : location_info := LocationInfo file_1 180 13 180 14
  def loc_235 : location_info := LocationInfo file_1 180 16 180 36
  def loc_236 : location_info := LocationInfo file_1 180 16 180 36
  def loc_237 : location_info := LocationInfo file_1 180 16 180 24
  def loc_238 : location_info := LocationInfo file_1 180 16 180 24
  def loc_241 : location_info := LocationInfo file_1 192 2 192 28
  def loc_242 : location_info := LocationInfo file_1 193 2 193 28
  def loc_243 : location_info := LocationInfo file_1 195 2 197 3
  def loc_244 : location_info := LocationInfo file_1 199 2 199 31
  def loc_245 : location_info := LocationInfo file_1 200 2 200 31
  def loc_246 : location_info := LocationInfo file_1 205 2 209 3
  def loc_247 : location_info := LocationInfo file_1 215 2 221 3
  def loc_248 : location_info := LocationInfo file_1 223 2 223 40
  def loc_249 : location_info := LocationInfo file_1 224 2 224 40
  def loc_250 : location_info := LocationInfo file_1 225 2 225 31
  def loc_251 : location_info := LocationInfo file_1 225 2 225 13
  def loc_252 : location_info := LocationInfo file_1 225 2 225 3
  def loc_253 : location_info := LocationInfo file_1 225 2 225 3
  def loc_254 : location_info := LocationInfo file_1 225 16 225 30
  def loc_255 : location_info := LocationInfo file_1 224 2 224 22
  def loc_256 : location_info := LocationInfo file_1 224 2 224 11
  def loc_257 : location_info := LocationInfo file_1 224 2 224 3
  def loc_258 : location_info := LocationInfo file_1 224 2 224 3
  def loc_259 : location_info := LocationInfo file_1 224 25 224 39
  def loc_260 : location_info := LocationInfo file_1 223 2 223 22
  def loc_261 : location_info := LocationInfo file_1 223 2 223 11
  def loc_262 : location_info := LocationInfo file_1 223 2 223 3
  def loc_263 : location_info := LocationInfo file_1 223 2 223 3
  def loc_264 : location_info := LocationInfo file_1 223 25 223 39
  def loc_265 : location_info := LocationInfo file_1 215 34 221 3
  def loc_266 : location_info := LocationInfo file_1 216 4 216 23
  def loc_267 : location_info := LocationInfo file_1 217 4 217 30
  def loc_268 : location_info := LocationInfo file_1 219 4 219 30
  def loc_269 : location_info := LocationInfo file_1 220 4 220 45
  def loc_270 : location_info := LocationInfo file_1 220 4 220 19
  def loc_271 : location_info := LocationInfo file_1 220 4 220 19
  def loc_272 : location_info := LocationInfo file_1 220 20 220 31
  def loc_273 : location_info := LocationInfo file_1 220 20 220 31
  def loc_274 : location_info := LocationInfo file_1 220 20 220 21
  def loc_275 : location_info := LocationInfo file_1 220 20 220 21
  def loc_276 : location_info := LocationInfo file_1 220 33 220 37
  def loc_277 : location_info := LocationInfo file_1 220 33 220 37
  def loc_278 : location_info := LocationInfo file_1 220 39 220 43
  def loc_279 : location_info := LocationInfo file_1 220 39 220 43
  def loc_280 : location_info := LocationInfo file_1 219 4 219 9
  def loc_281 : location_info := LocationInfo file_1 219 12 219 29
  def loc_282 : location_info := LocationInfo file_1 219 12 219 29
  def loc_283 : location_info := LocationInfo file_1 219 12 219 17
  def loc_284 : location_info := LocationInfo file_1 219 12 219 17
  def loc_285 : location_info := LocationInfo file_1 217 18 217 29
  def loc_286 : location_info := LocationInfo file_1 217 18 217 29
  def loc_287 : location_info := LocationInfo file_1 217 18 217 23
  def loc_288 : location_info := LocationInfo file_1 217 18 217 23
  def loc_291 : location_info := LocationInfo file_1 216 17 216 22
  def loc_292 : location_info := LocationInfo file_1 216 17 216 22
  def loc_295 : location_info := LocationInfo file_1 215 9 215 32
  def loc_296 : location_info := LocationInfo file_1 215 9 215 14
  def loc_297 : location_info := LocationInfo file_1 215 9 215 14
  def loc_298 : location_info := LocationInfo file_1 215 18 215 32
  def loc_299 : location_info := LocationInfo file_1 205 34 209 3
  def loc_300 : location_info := LocationInfo file_1 206 4 206 23
  def loc_301 : location_info := LocationInfo file_1 207 4 207 24
  def loc_302 : location_info := LocationInfo file_1 208 4 208 34
  def loc_303 : location_info := LocationInfo file_1 208 4 208 14
  def loc_304 : location_info := LocationInfo file_1 208 4 208 14
  def loc_305 : location_info := LocationInfo file_1 208 15 208 26
  def loc_306 : location_info := LocationInfo file_1 208 15 208 26
  def loc_307 : location_info := LocationInfo file_1 208 15 208 16
  def loc_308 : location_info := LocationInfo file_1 208 15 208 16
  def loc_309 : location_info := LocationInfo file_1 208 28 208 32
  def loc_310 : location_info := LocationInfo file_1 208 28 208 32
  def loc_311 : location_info := LocationInfo file_1 207 4 207 9
  def loc_312 : location_info := LocationInfo file_1 207 12 207 23
  def loc_313 : location_info := LocationInfo file_1 207 12 207 23
  def loc_314 : location_info := LocationInfo file_1 207 12 207 17
  def loc_315 : location_info := LocationInfo file_1 207 12 207 17
  def loc_316 : location_info := LocationInfo file_1 206 17 206 22
  def loc_317 : location_info := LocationInfo file_1 206 17 206 22
  def loc_320 : location_info := LocationInfo file_1 205 9 205 32
  def loc_321 : location_info := LocationInfo file_1 205 9 205 14
  def loc_322 : location_info := LocationInfo file_1 205 9 205 14
  def loc_323 : location_info := LocationInfo file_1 205 18 205 32
  def loc_324 : location_info := LocationInfo file_1 200 2 200 7
  def loc_325 : location_info := LocationInfo file_1 200 10 200 30
  def loc_326 : location_info := LocationInfo file_1 200 10 200 30
  def loc_327 : location_info := LocationInfo file_1 200 10 200 19
  def loc_328 : location_info := LocationInfo file_1 200 10 200 11
  def loc_329 : location_info := LocationInfo file_1 200 10 200 11
  def loc_330 : location_info := LocationInfo file_1 199 2 199 7
  def loc_331 : location_info := LocationInfo file_1 199 10 199 30
  def loc_332 : location_info := LocationInfo file_1 199 10 199 30
  def loc_333 : location_info := LocationInfo file_1 199 10 199 19
  def loc_334 : location_info := LocationInfo file_1 199 10 199 11
  def loc_335 : location_info := LocationInfo file_1 199 10 199 11
  def loc_336 : location_info := LocationInfo file_1 195 37 197 3
  def loc_337 : location_info := LocationInfo file_1 196 4 196 11
  def loc_339 : location_info := LocationInfo file_1 195 2 197 3
  def loc_340 : location_info := LocationInfo file_1 195 6 195 35
  def loc_341 : location_info := LocationInfo file_1 195 6 195 17
  def loc_342 : location_info := LocationInfo file_1 195 6 195 17
  def loc_343 : location_info := LocationInfo file_1 195 6 195 7
  def loc_344 : location_info := LocationInfo file_1 195 6 195 7
  def loc_345 : location_info := LocationInfo file_1 195 21 195 35
  def loc_348 : location_info := LocationInfo file_1 282 2 282 12
  def loc_349 : location_info := LocationInfo file_1 283 2 283 28
  def loc_350 : location_info := LocationInfo file_1 284 2 284 32
  def loc_351 : location_info := LocationInfo file_1 287 2 287 20
  def loc_352 : location_info := LocationInfo file_1 288 2 288 40
  def loc_353 : location_info := LocationInfo file_1 288 40 288 23
  def loc_354 : location_info := LocationInfo file_1 289 2 295 3
  def loc_355 : location_info := LocationInfo file_1 298 2 298 31
  def loc_356 : location_info := LocationInfo file_1 299 2 303 3
  def loc_357 : location_info := LocationInfo file_1 305 2 312 3
  def loc_358 : location_info := LocationInfo file_1 314 2 314 14
  def loc_359 : location_info := LocationInfo file_1 316 0 317 22
  def loc_360 : location_info := LocationInfo file_1 317 2 317 22
  def loc_361 : location_info := LocationInfo file_1 319 2 319 13
  def loc_362 : location_info := LocationInfo file_1 319 9 319 12
  def loc_363 : location_info := LocationInfo file_1 319 9 319 12
  def loc_364 : location_info := LocationInfo file_1 317 2 317 11
  def loc_365 : location_info := LocationInfo file_1 317 2 317 11
  def loc_366 : location_info := LocationInfo file_1 317 12 317 20
  def loc_367 : location_info := LocationInfo file_1 317 13 317 20
  def loc_368 : location_info := LocationInfo file_1 317 13 317 14
  def loc_369 : location_info := LocationInfo file_1 317 13 317 14
  def loc_370 : location_info := LocationInfo file_1 314 2 314 5
  def loc_371 : location_info := LocationInfo file_1 314 8 314 13
  def loc_372 : location_info := LocationInfo file_1 314 8 314 13
  def loc_373 : location_info := LocationInfo file_1 305 36 307 3
  def loc_374 : location_info := LocationInfo file_1 306 4 306 45
  def loc_375 : location_info := LocationInfo file_1 306 4 306 24
  def loc_376 : location_info := LocationInfo file_1 306 4 306 13
  def loc_377 : location_info := LocationInfo file_1 306 4 306 5
  def loc_378 : location_info := LocationInfo file_1 306 4 306 5
  def loc_379 : location_info := LocationInfo file_1 306 27 306 44
  def loc_380 : location_info := LocationInfo file_1 306 27 306 44
  def loc_381 : location_info := LocationInfo file_1 306 27 306 32
  def loc_382 : location_info := LocationInfo file_1 306 27 306 32
  def loc_383 : location_info := LocationInfo file_1 307 9 312 3
  def loc_384 : location_info := LocationInfo file_1 308 4 308 79
  def loc_385 : location_info := LocationInfo file_1 309 4 309 46
  def loc_386 : location_info := LocationInfo file_1 310 4 310 50
  def loc_387 : location_info := LocationInfo file_1 311 4 311 37
  def loc_388 : location_info := LocationInfo file_1 311 4 311 24
  def loc_389 : location_info := LocationInfo file_1 311 4 311 13
  def loc_390 : location_info := LocationInfo file_1 311 4 311 5
  def loc_391 : location_info := LocationInfo file_1 311 4 311 5
  def loc_392 : location_info := LocationInfo file_1 311 27 311 36
  def loc_393 : location_info := LocationInfo file_1 311 27 311 36
  def loc_394 : location_info := LocationInfo file_1 310 4 310 19
  def loc_395 : location_info := LocationInfo file_1 310 4 310 13
  def loc_396 : location_info := LocationInfo file_1 310 4 310 13
  def loc_397 : location_info := LocationInfo file_1 310 22 310 49
  def loc_398 : location_info := LocationInfo file_1 310 22 310 33
  def loc_399 : location_info := LocationInfo file_1 310 22 310 33
  def loc_400 : location_info := LocationInfo file_1 310 22 310 27
  def loc_401 : location_info := LocationInfo file_1 310 22 310 27
  def loc_402 : location_info := LocationInfo file_1 310 36 310 49
  def loc_403 : location_info := LocationInfo file_1 310 36 310 49
  def loc_404 : location_info := LocationInfo file_1 310 36 310 37
  def loc_405 : location_info := LocationInfo file_1 310 36 310 37
  def loc_406 : location_info := LocationInfo file_1 309 4 309 25
  def loc_407 : location_info := LocationInfo file_1 309 4 309 13
  def loc_408 : location_info := LocationInfo file_1 309 4 309 13
  def loc_409 : location_info := LocationInfo file_1 309 28 309 45
  def loc_410 : location_info := LocationInfo file_1 309 28 309 45
  def loc_411 : location_info := LocationInfo file_1 309 28 309 33
  def loc_412 : location_info := LocationInfo file_1 309 28 309 33
  def loc_413 : location_info := LocationInfo file_1 308 4 308 13
  def loc_414 : location_info := LocationInfo file_1 308 16 308 78
  def loc_415 : location_info := LocationInfo file_1 308 38 308 78
  def loc_416 : location_info := LocationInfo file_1 308 39 308 61
  def loc_417 : location_info := LocationInfo file_1 308 56 308 61
  def loc_418 : location_info := LocationInfo file_1 308 56 308 61
  def loc_419 : location_info := LocationInfo file_1 308 64 308 77
  def loc_420 : location_info := LocationInfo file_1 308 64 308 77
  def loc_421 : location_info := LocationInfo file_1 308 64 308 65
  def loc_422 : location_info := LocationInfo file_1 308 64 308 65
  def loc_423 : location_info := LocationInfo file_1 305 6 305 34
  def loc_424 : location_info := LocationInfo file_1 305 6 305 19
  def loc_425 : location_info := LocationInfo file_1 305 6 305 19
  def loc_426 : location_info := LocationInfo file_1 305 6 305 7
  def loc_427 : location_info := LocationInfo file_1 305 6 305 7
  def loc_428 : location_info := LocationInfo file_1 305 23 305 34
  def loc_429 : location_info := LocationInfo file_1 305 23 305 34
  def loc_430 : location_info := LocationInfo file_1 305 23 305 28
  def loc_431 : location_info := LocationInfo file_1 305 23 305 28
  def loc_432 : location_info := LocationInfo file_1 299 31 303 3
  def loc_433 : location_info := LocationInfo file_1 301 4 301 25
  def loc_434 : location_info := LocationInfo file_1 302 4 302 14
  def loc_435 : location_info := LocationInfo file_1 301 4 301 7
  def loc_436 : location_info := LocationInfo file_1 301 10 301 24
  def loc_437 : location_info := LocationInfo file_1 299 2 303 3
  def loc_438 : location_info := LocationInfo file_1 299 6 299 29
  def loc_439 : location_info := LocationInfo file_1 299 6 299 11
  def loc_440 : location_info := LocationInfo file_1 299 6 299 11
  def loc_441 : location_info := LocationInfo file_1 299 15 299 29
  def loc_442 : location_info := LocationInfo file_1 298 2 298 7
  def loc_443 : location_info := LocationInfo file_1 298 10 298 30
  def loc_444 : location_info := LocationInfo file_1 298 10 298 30
  def loc_445 : location_info := LocationInfo file_1 298 10 298 19
  def loc_446 : location_info := LocationInfo file_1 298 10 298 11
  def loc_447 : location_info := LocationInfo file_1 298 10 298 11
  def loc_448 : location_info := LocationInfo file_1 289 46 295 3
  def loc_449 : location_info := LocationInfo file_1 290 4 290 53
  def loc_450 : location_info := LocationInfo file_1 292 4 292 39
  def loc_451 : location_info := LocationInfo file_1 293 4 293 16
  def loc_452 : location_info := LocationInfo file_1 294 4 294 14
  def loc_453 : location_info := LocationInfo file_1 293 4 293 7
  def loc_454 : location_info := LocationInfo file_1 293 10 293 15
  def loc_455 : location_info := LocationInfo file_1 293 10 293 15
  def loc_456 : location_info := LocationInfo file_1 292 4 292 24
  def loc_457 : location_info := LocationInfo file_1 292 4 292 13
  def loc_458 : location_info := LocationInfo file_1 292 4 292 5
  def loc_459 : location_info := LocationInfo file_1 292 4 292 5
  def loc_460 : location_info := LocationInfo file_1 292 27 292 38
  def loc_461 : location_info := LocationInfo file_1 292 27 292 38
  def loc_462 : location_info := LocationInfo file_1 292 27 292 32
  def loc_463 : location_info := LocationInfo file_1 292 27 292 32
  def loc_464 : location_info := LocationInfo file_1 290 32 290 52
  def loc_465 : location_info := LocationInfo file_1 290 32 290 52
  def loc_466 : location_info := LocationInfo file_1 290 32 290 41
  def loc_467 : location_info := LocationInfo file_1 290 32 290 33
  def loc_468 : location_info := LocationInfo file_1 290 32 290 33
  def loc_471 : location_info := LocationInfo file_1 289 2 295 3
  def loc_472 : location_info := LocationInfo file_1 289 6 289 44
  def loc_473 : location_info := LocationInfo file_1 289 6 289 26
  def loc_474 : location_info := LocationInfo file_1 289 6 289 26
  def loc_475 : location_info := LocationInfo file_1 289 6 289 15
  def loc_476 : location_info := LocationInfo file_1 289 6 289 7
  def loc_477 : location_info := LocationInfo file_1 289 6 289 7
  def loc_478 : location_info := LocationInfo file_1 289 30 289 44
  def loc_479 : location_info := LocationInfo file_1 288 27 288 39
  def loc_480 : location_info := LocationInfo file_1 288 28 288 39
  def loc_481 : location_info := LocationInfo file_1 288 29 288 30
  def loc_482 : location_info := LocationInfo file_1 288 29 288 30
  def loc_483 : location_info := LocationInfo file_1 287 2 287 9
  def loc_484 : location_info := LocationInfo file_1 287 2 287 9
  def loc_485 : location_info := LocationInfo file_1 287 10 287 18
  def loc_486 : location_info := LocationInfo file_1 287 11 287 18
  def loc_487 : location_info := LocationInfo file_1 287 11 287 12
  def loc_488 : location_info := LocationInfo file_1 287 11 287 12
  def loc_491 : location_info := LocationInfo file_1 332 2 332 41
  def loc_492 : location_info := LocationInfo file_1 333 2 335 3
  def loc_493 : location_info := LocationInfo file_1 336 2 336 18
  def loc_494 : location_info := LocationInfo file_1 340 2 346 3
  def loc_495 : location_info := LocationInfo file_1 348 2 348 24
  def loc_496 : location_info := LocationInfo file_1 348 9 348 23
  def loc_497 : location_info := LocationInfo file_1 340 30 346 3
  def loc_498 : location_info := LocationInfo file_1 341 4 341 37
  def loc_499 : location_info := LocationInfo file_1 342 4 344 5
  def loc_500 : location_info := LocationInfo file_1 345 4 345 20
  def loc_501 : location_info := LocationInfo file_1 345 4 345 5
  def loc_502 : location_info := LocationInfo file_1 345 8 345 19
  def loc_503 : location_info := LocationInfo file_1 345 8 345 19
  def loc_504 : location_info := LocationInfo file_1 345 8 345 9
  def loc_505 : location_info := LocationInfo file_1 345 8 345 9
  def loc_506 : location_info := LocationInfo file_1 342 31 344 5
  def loc_507 : location_info := LocationInfo file_1 343 6 343 17
  def loc_508 : location_info := LocationInfo file_1 343 13 343 16
  def loc_509 : location_info := LocationInfo file_1 343 13 343 16
  def loc_510 : location_info := LocationInfo file_1 342 4 344 5
  def loc_511 : location_info := LocationInfo file_1 342 8 342 29
  def loc_512 : location_info := LocationInfo file_1 342 8 342 11
  def loc_513 : location_info := LocationInfo file_1 342 8 342 11
  def loc_514 : location_info := LocationInfo file_1 342 15 342 29
  def loc_515 : location_info := LocationInfo file_1 341 4 341 7
  def loc_516 : location_info := LocationInfo file_1 341 10 341 36
  def loc_517 : location_info := LocationInfo file_1 341 10 341 33
  def loc_518 : location_info := LocationInfo file_1 341 10 341 33
  def loc_519 : location_info := LocationInfo file_1 341 34 341 35
  def loc_520 : location_info := LocationInfo file_1 341 34 341 35
  def loc_521 : location_info := LocationInfo file_1 340 9 340 28
  def loc_522 : location_info := LocationInfo file_1 340 9 340 10
  def loc_523 : location_info := LocationInfo file_1 340 9 340 10
  def loc_524 : location_info := LocationInfo file_1 340 14 340 28
  def loc_525 : location_info := LocationInfo file_1 336 2 336 3
  def loc_526 : location_info := LocationInfo file_1 336 6 336 17
  def loc_527 : location_info := LocationInfo file_1 336 6 336 17
  def loc_528 : location_info := LocationInfo file_1 336 6 336 7
  def loc_529 : location_info := LocationInfo file_1 336 6 336 7
  def loc_530 : location_info := LocationInfo file_1 333 29 335 3
  def loc_531 : location_info := LocationInfo file_1 334 4 334 15
  def loc_532 : location_info := LocationInfo file_1 334 11 334 14
  def loc_533 : location_info := LocationInfo file_1 334 11 334 14
  def loc_534 : location_info := LocationInfo file_1 333 2 335 3
  def loc_535 : location_info := LocationInfo file_1 333 6 333 27
  def loc_536 : location_info := LocationInfo file_1 333 6 333 9
  def loc_537 : location_info := LocationInfo file_1 333 6 333 9
  def loc_538 : location_info := LocationInfo file_1 333 13 333 27
  def loc_539 : location_info := LocationInfo file_1 332 14 332 40
  def loc_540 : location_info := LocationInfo file_1 332 14 332 37
  def loc_541 : location_info := LocationInfo file_1 332 14 332 37
  def loc_542 : location_info := LocationInfo file_1 332 38 332 39
  def loc_543 : location_info := LocationInfo file_1 332 38 332 39
  def loc_548 : location_info := LocationInfo file_1 388 2 388 28
  def loc_549 : location_info := LocationInfo file_1 389 2 389 29
  def loc_550 : location_info := LocationInfo file_1 391 2 391 25
  def loc_551 : location_info := LocationInfo file_1 393 2 393 20
  def loc_552 : location_info := LocationInfo file_1 394 2 394 40
  def loc_553 : location_info := LocationInfo file_1 394 40 394 23
  def loc_554 : location_info := LocationInfo file_1 400 2 400 31
  def loc_555 : location_info := LocationInfo file_1 410 2 455 3
  def loc_556 : location_info := LocationInfo file_1 457 2 457 22
  def loc_557 : location_info := LocationInfo file_1 459 2 459 13
  def loc_558 : location_info := LocationInfo file_1 459 9 459 12
  def loc_559 : location_info := LocationInfo file_1 459 9 459 12
  def loc_560 : location_info := LocationInfo file_1 457 2 457 11
  def loc_561 : location_info := LocationInfo file_1 457 2 457 11
  def loc_562 : location_info := LocationInfo file_1 457 12 457 20
  def loc_563 : location_info := LocationInfo file_1 457 13 457 20
  def loc_564 : location_info := LocationInfo file_1 457 13 457 14
  def loc_565 : location_info := LocationInfo file_1 457 13 457 14
  def loc_566 : location_info := LocationInfo file_1 410 34 455 3
  def loc_567 : location_info := LocationInfo file_1 411 4 411 25
  def loc_568 : location_info := LocationInfo file_1 412 4 412 34
  def loc_569 : location_info := LocationInfo file_1 413 4 413 38
  def loc_570 : location_info := LocationInfo file_1 414 4 414 24
  def loc_571 : location_info := LocationInfo file_1 416 4 416 51
  def loc_572 : location_info := LocationInfo file_1 416 51 416 31
  def loc_573 : location_info := LocationInfo file_1 418 4 418 67
  def loc_574 : location_info := LocationInfo file_1 425 4 452 5
  def loc_575 : location_info := LocationInfo file_1 454 4 454 30
  def loc_576 : location_info := LocationInfo file_1 454 4 454 8
  def loc_577 : location_info := LocationInfo file_1 454 11 454 29
  def loc_578 : location_info := LocationInfo file_1 454 12 454 29
  def loc_579 : location_info := LocationInfo file_1 454 12 454 17
  def loc_580 : location_info := LocationInfo file_1 454 12 454 17
  def loc_581 : location_info := LocationInfo file_1 425 61 452 5
  def loc_582 : location_info := LocationInfo file_1 426 6 426 38
  def loc_583 : location_info := LocationInfo file_1 427 6 427 57
  def loc_584 : location_info := LocationInfo file_1 428 6 428 42
  def loc_585 : location_info := LocationInfo file_1 428 42 428 27
  def loc_586 : location_info := LocationInfo file_1 429 6 429 52
  def loc_587 : location_info := LocationInfo file_1 431 6 438 7
  def loc_588 : location_info := LocationInfo file_1 444 6 448 7
  def loc_589 : location_info := LocationInfo file_1 450 6 450 26
  def loc_590 : location_info := LocationInfo file_1 451 6 451 12
  def loc_591 : location_info := LocationInfo file_1 450 6 450 9
  def loc_592 : location_info := LocationInfo file_1 450 12 450 25
  def loc_593 : location_info := LocationInfo file_1 450 20 450 25
  def loc_594 : location_info := LocationInfo file_1 450 20 450 25
  def loc_595 : location_info := LocationInfo file_1 444 41 448 7
  def loc_596 : location_info := LocationInfo file_1 445 8 445 34
  def loc_597 : location_info := LocationInfo file_1 446 8 446 22
  def loc_598 : location_info := LocationInfo file_1 447 8 447 35
  def loc_599 : location_info := LocationInfo file_1 447 8 447 19
  def loc_600 : location_info := LocationInfo file_1 447 8 447 13
  def loc_601 : location_info := LocationInfo file_1 447 8 447 13
  def loc_602 : location_info := LocationInfo file_1 447 22 447 34
  def loc_603 : location_info := LocationInfo file_1 447 22 447 34
  def loc_604 : location_info := LocationInfo file_1 446 8 446 13
  def loc_605 : location_info := LocationInfo file_1 446 9 446 13
  def loc_606 : location_info := LocationInfo file_1 446 9 446 13
  def loc_607 : location_info := LocationInfo file_1 446 16 446 21
  def loc_608 : location_info := LocationInfo file_1 446 16 446 21
  def loc_609 : location_info := LocationInfo file_1 445 8 445 25
  def loc_610 : location_info := LocationInfo file_1 445 8 445 13
  def loc_611 : location_info := LocationInfo file_1 445 8 445 13
  def loc_612 : location_info := LocationInfo file_1 445 28 445 33
  def loc_613 : location_info := LocationInfo file_1 445 28 445 33
  def loc_614 : location_info := LocationInfo file_1 445 29 445 33
  def loc_615 : location_info := LocationInfo file_1 445 29 445 33
  def loc_616 : location_info := LocationInfo file_1 444 6 448 7
  def loc_617 : location_info := LocationInfo file_1 444 10 444 39
  def loc_618 : location_info := LocationInfo file_1 444 10 444 22
  def loc_619 : location_info := LocationInfo file_1 444 10 444 22
  def loc_620 : location_info := LocationInfo file_1 444 26 444 39
  def loc_621 : location_info := LocationInfo file_1 444 26 444 39
  def loc_622 : location_info := LocationInfo file_1 444 26 444 27
  def loc_623 : location_info := LocationInfo file_1 444 26 444 27
  def loc_624 : location_info := LocationInfo file_1 431 62 433 7
  def loc_625 : location_info := LocationInfo file_1 432 8 432 27
  def loc_626 : location_info := LocationInfo file_1 432 8 432 13
  def loc_627 : location_info := LocationInfo file_1 432 9 432 13
  def loc_628 : location_info := LocationInfo file_1 432 9 432 13
  def loc_629 : location_info := LocationInfo file_1 432 16 432 26
  def loc_630 : location_info := LocationInfo file_1 432 16 432 26
  def loc_631 : location_info := LocationInfo file_1 433 13 438 7
  def loc_632 : location_info := LocationInfo file_1 434 8 434 76
  def loc_633 : location_info := LocationInfo file_1 435 8 435 78
  def loc_634 : location_info := LocationInfo file_1 436 8 436 43
  def loc_635 : location_info := LocationInfo file_1 437 8 437 26
  def loc_636 : location_info := LocationInfo file_1 437 8 437 13
  def loc_637 : location_info := LocationInfo file_1 437 9 437 13
  def loc_638 : location_info := LocationInfo file_1 437 9 437 13
  def loc_639 : location_info := LocationInfo file_1 437 16 437 25
  def loc_640 : location_info := LocationInfo file_1 437 16 437 25
  def loc_641 : location_info := LocationInfo file_1 436 8 436 29
  def loc_642 : location_info := LocationInfo file_1 436 8 436 17
  def loc_643 : location_info := LocationInfo file_1 436 8 436 17
  def loc_644 : location_info := LocationInfo file_1 436 32 436 42
  def loc_645 : location_info := LocationInfo file_1 436 32 436 42
  def loc_646 : location_info := LocationInfo file_1 435 8 435 23
  def loc_647 : location_info := LocationInfo file_1 435 8 435 17
  def loc_648 : location_info := LocationInfo file_1 435 8 435 17
  def loc_649 : location_info := LocationInfo file_1 435 26 435 77
  def loc_650 : location_info := LocationInfo file_1 435 26 435 36
  def loc_651 : location_info := LocationInfo file_1 435 26 435 36
  def loc_652 : location_info := LocationInfo file_1 435 39 435 77
  def loc_653 : location_info := LocationInfo file_1 435 40 435 52
  def loc_654 : location_info := LocationInfo file_1 435 40 435 52
  def loc_655 : location_info := LocationInfo file_1 435 55 435 76
  def loc_656 : location_info := LocationInfo file_1 435 55 435 60
  def loc_657 : location_info := LocationInfo file_1 435 55 435 60
  def loc_658 : location_info := LocationInfo file_1 435 63 435 76
  def loc_659 : location_info := LocationInfo file_1 435 63 435 76
  def loc_660 : location_info := LocationInfo file_1 435 63 435 64
  def loc_661 : location_info := LocationInfo file_1 435 63 435 64
  def loc_662 : location_info := LocationInfo file_1 434 8 434 17
  def loc_663 : location_info := LocationInfo file_1 434 20 434 75
  def loc_664 : location_info := LocationInfo file_1 434 42 434 75
  def loc_665 : location_info := LocationInfo file_1 434 43 434 48
  def loc_666 : location_info := LocationInfo file_1 434 43 434 48
  def loc_667 : location_info := LocationInfo file_1 434 51 434 74
  def loc_668 : location_info := LocationInfo file_1 434 52 434 57
  def loc_669 : location_info := LocationInfo file_1 434 52 434 57
  def loc_670 : location_info := LocationInfo file_1 434 60 434 73
  def loc_671 : location_info := LocationInfo file_1 434 60 434 73
  def loc_672 : location_info := LocationInfo file_1 434 60 434 61
  def loc_673 : location_info := LocationInfo file_1 434 60 434 61
  def loc_674 : location_info := LocationInfo file_1 431 10 431 60
  def loc_675 : location_info := LocationInfo file_1 431 10 431 46
  def loc_676 : location_info := LocationInfo file_1 431 10 431 22
  def loc_677 : location_info := LocationInfo file_1 431 10 431 22
  def loc_678 : location_info := LocationInfo file_1 431 25 431 46
  def loc_679 : location_info := LocationInfo file_1 431 25 431 30
  def loc_680 : location_info := LocationInfo file_1 431 25 431 30
  def loc_681 : location_info := LocationInfo file_1 431 33 431 46
  def loc_682 : location_info := LocationInfo file_1 431 33 431 46
  def loc_683 : location_info := LocationInfo file_1 431 33 431 34
  def loc_684 : location_info := LocationInfo file_1 431 33 431 34
  def loc_685 : location_info := LocationInfo file_1 431 50 431 60
  def loc_686 : location_info := LocationInfo file_1 431 50 431 60
  def loc_687 : location_info := LocationInfo file_1 429 6 429 11
  def loc_688 : location_info := LocationInfo file_1 429 14 429 51
  def loc_689 : location_info := LocationInfo file_1 429 14 429 36
  def loc_690 : location_info := LocationInfo file_1 429 31 429 36
  def loc_691 : location_info := LocationInfo file_1 429 31 429 36
  def loc_692 : location_info := LocationInfo file_1 429 39 429 51
  def loc_693 : location_info := LocationInfo file_1 429 39 429 51
  def loc_694 : location_info := LocationInfo file_1 428 32 428 41
  def loc_695 : location_info := LocationInfo file_1 428 33 428 41
  def loc_696 : location_info := LocationInfo file_1 428 35 428 40
  def loc_697 : location_info := LocationInfo file_1 428 35 428 40
  def loc_698 : location_info := LocationInfo file_1 427 39 427 56
  def loc_699 : location_info := LocationInfo file_1 427 39 427 56
  def loc_700 : location_info := LocationInfo file_1 427 39 427 44
  def loc_701 : location_info := LocationInfo file_1 427 39 427 44
  def loc_704 : location_info := LocationInfo file_1 426 26 426 37
  def loc_705 : location_info := LocationInfo file_1 426 26 426 37
  def loc_706 : location_info := LocationInfo file_1 426 26 426 31
  def loc_707 : location_info := LocationInfo file_1 426 26 426 31
  def loc_710 : location_info := LocationInfo file_1 425 4 452 5
  def loc_711 : location_info := LocationInfo file_1 425 8 425 59
  def loc_712 : location_info := LocationInfo file_1 425 8 425 44
  def loc_713 : location_info := LocationInfo file_1 425 8 425 20
  def loc_714 : location_info := LocationInfo file_1 425 8 425 20
  def loc_715 : location_info := LocationInfo file_1 425 23 425 44
  def loc_716 : location_info := LocationInfo file_1 425 23 425 28
  def loc_717 : location_info := LocationInfo file_1 425 23 425 28
  def loc_718 : location_info := LocationInfo file_1 425 31 425 44
  def loc_719 : location_info := LocationInfo file_1 425 31 425 44
  def loc_720 : location_info := LocationInfo file_1 425 31 425 32
  def loc_721 : location_info := LocationInfo file_1 425 31 425 32
  def loc_722 : location_info := LocationInfo file_1 425 48 425 59
  def loc_723 : location_info := LocationInfo file_1 425 48 425 59
  def loc_724 : location_info := LocationInfo file_1 425 48 425 53
  def loc_725 : location_info := LocationInfo file_1 425 48 425 53
  def loc_726 : location_info := LocationInfo file_1 418 4 418 20
  def loc_727 : location_info := LocationInfo file_1 418 4 418 20
  def loc_728 : location_info := LocationInfo file_1 418 21 418 43
  def loc_729 : location_info := LocationInfo file_1 418 38 418 43
  def loc_730 : location_info := LocationInfo file_1 418 38 418 43
  def loc_731 : location_info := LocationInfo file_1 418 45 418 50
  def loc_732 : location_info := LocationInfo file_1 418 45 418 50
  def loc_733 : location_info := LocationInfo file_1 418 52 418 65
  def loc_734 : location_info := LocationInfo file_1 418 53 418 65
  def loc_735 : location_info := LocationInfo file_1 416 41 416 50
  def loc_736 : location_info := LocationInfo file_1 416 42 416 50
  def loc_737 : location_info := LocationInfo file_1 416 44 416 49
  def loc_738 : location_info := LocationInfo file_1 416 44 416 49
  def loc_739 : location_info := LocationInfo file_1 413 32 413 37
  def loc_740 : location_info := LocationInfo file_1 413 32 413 37
  def loc_741 : location_info := LocationInfo file_1 413 33 413 37
  def loc_742 : location_info := LocationInfo file_1 413 33 413 37
  def loc_745 : location_info := LocationInfo file_1 410 9 410 32
  def loc_746 : location_info := LocationInfo file_1 410 9 410 14
  def loc_747 : location_info := LocationInfo file_1 410 9 410 14
  def loc_748 : location_info := LocationInfo file_1 410 10 410 14
  def loc_749 : location_info := LocationInfo file_1 410 10 410 14
  def loc_750 : location_info := LocationInfo file_1 410 18 410 32
  def loc_751 : location_info := LocationInfo file_1 400 2 400 6
  def loc_752 : location_info := LocationInfo file_1 400 9 400 30
  def loc_753 : location_info := LocationInfo file_1 400 10 400 30
  def loc_754 : location_info := LocationInfo file_1 400 10 400 19
  def loc_755 : location_info := LocationInfo file_1 400 10 400 11
  def loc_756 : location_info := LocationInfo file_1 400 10 400 11
  def loc_757 : location_info := LocationInfo file_1 394 27 394 39
  def loc_758 : location_info := LocationInfo file_1 394 28 394 39
  def loc_759 : location_info := LocationInfo file_1 394 29 394 30
  def loc_760 : location_info := LocationInfo file_1 394 29 394 30
  def loc_761 : location_info := LocationInfo file_1 393 2 393 9
  def loc_762 : location_info := LocationInfo file_1 393 2 393 9
  def loc_763 : location_info := LocationInfo file_1 393 10 393 18
  def loc_764 : location_info := LocationInfo file_1 393 11 393 18
  def loc_765 : location_info := LocationInfo file_1 393 11 393 12
  def loc_766 : location_info := LocationInfo file_1 393 11 393 12
  def loc_767 : location_info := LocationInfo file_1 391 2 391 7
  def loc_768 : location_info := LocationInfo file_1 391 2 391 25
  def loc_769 : location_info := LocationInfo file_1 391 2 391 25
  def loc_770 : location_info := LocationInfo file_1 391 2 391 7
  def loc_771 : location_info := LocationInfo file_1 391 11 391 24
  def loc_772 : location_info := LocationInfo file_1 391 11 391 24
  def loc_773 : location_info := LocationInfo file_1 391 11 391 12
  def loc_774 : location_info := LocationInfo file_1 391 11 391 12
  def loc_775 : location_info := LocationInfo file_1 389 14 389 28
  def loc_780 : location_info := LocationInfo file_1 483 2 483 66
  def loc_781 : location_info := LocationInfo file_1 485 2 487 3
  def loc_782 : location_info := LocationInfo file_1 489 2 489 18
  def loc_783 : location_info := LocationInfo file_1 493 2 502 3
  def loc_784 : location_info := LocationInfo file_1 504 2 504 24
  def loc_785 : location_info := LocationInfo file_1 504 9 504 23
  def loc_786 : location_info := LocationInfo file_1 493 30 502 3
  def loc_787 : location_info := LocationInfo file_1 494 4 494 62
  def loc_788 : location_info := LocationInfo file_1 496 4 498 5
  def loc_789 : location_info := LocationInfo file_1 500 4 500 20
  def loc_790 : location_info := LocationInfo file_1 500 4 500 5
  def loc_791 : location_info := LocationInfo file_1 500 8 500 19
  def loc_792 : location_info := LocationInfo file_1 500 8 500 19
  def loc_793 : location_info := LocationInfo file_1 500 8 500 9
  def loc_794 : location_info := LocationInfo file_1 500 8 500 9
  def loc_795 : location_info := LocationInfo file_1 496 31 498 5
  def loc_796 : location_info := LocationInfo file_1 497 6 497 17
  def loc_797 : location_info := LocationInfo file_1 497 13 497 16
  def loc_798 : location_info := LocationInfo file_1 497 13 497 16
  def loc_799 : location_info := LocationInfo file_1 496 4 498 5
  def loc_800 : location_info := LocationInfo file_1 496 8 496 29
  def loc_801 : location_info := LocationInfo file_1 496 8 496 11
  def loc_802 : location_info := LocationInfo file_1 496 8 496 11
  def loc_803 : location_info := LocationInfo file_1 496 15 496 29
  def loc_804 : location_info := LocationInfo file_1 494 4 494 7
  def loc_805 : location_info := LocationInfo file_1 494 10 494 61
  def loc_806 : location_info := LocationInfo file_1 494 10 494 44
  def loc_807 : location_info := LocationInfo file_1 494 10 494 44
  def loc_808 : location_info := LocationInfo file_1 494 45 494 46
  def loc_809 : location_info := LocationInfo file_1 494 45 494 46
  def loc_810 : location_info := LocationInfo file_1 494 48 494 53
  def loc_811 : location_info := LocationInfo file_1 494 48 494 53
  def loc_812 : location_info := LocationInfo file_1 494 55 494 60
  def loc_813 : location_info := LocationInfo file_1 494 55 494 60
  def loc_814 : location_info := LocationInfo file_1 493 9 493 28
  def loc_815 : location_info := LocationInfo file_1 493 9 493 10
  def loc_816 : location_info := LocationInfo file_1 493 9 493 10
  def loc_817 : location_info := LocationInfo file_1 493 14 493 28
  def loc_818 : location_info := LocationInfo file_1 489 2 489 3
  def loc_819 : location_info := LocationInfo file_1 489 6 489 17
  def loc_820 : location_info := LocationInfo file_1 489 6 489 17
  def loc_821 : location_info := LocationInfo file_1 489 6 489 7
  def loc_822 : location_info := LocationInfo file_1 489 6 489 7
  def loc_823 : location_info := LocationInfo file_1 485 29 487 3
  def loc_824 : location_info := LocationInfo file_1 486 4 486 15
  def loc_825 : location_info := LocationInfo file_1 486 11 486 14
  def loc_826 : location_info := LocationInfo file_1 486 11 486 14
  def loc_827 : location_info := LocationInfo file_1 485 2 487 3
  def loc_828 : location_info := LocationInfo file_1 485 6 485 27
  def loc_829 : location_info := LocationInfo file_1 485 6 485 9
  def loc_830 : location_info := LocationInfo file_1 485 6 485 9
  def loc_831 : location_info := LocationInfo file_1 485 13 485 27
  def loc_832 : location_info := LocationInfo file_1 483 14 483 65
  def loc_833 : location_info := LocationInfo file_1 483 14 483 48
  def loc_834 : location_info := LocationInfo file_1 483 14 483 48
  def loc_835 : location_info := LocationInfo file_1 483 49 483 50
  def loc_836 : location_info := LocationInfo file_1 483 49 483 50
  def loc_837 : location_info := LocationInfo file_1 483 52 483 57
  def loc_838 : location_info := LocationInfo file_1 483 52 483 57
  def loc_839 : location_info := LocationInfo file_1 483 59 483 64
  def loc_840 : location_info := LocationInfo file_1 483 59 483 64

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [atomic_flag]. -/
  def struct_atomic_flag : struct_layout := {
    sl_members := [
      (some "_Value", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [spinlock]. -/
  def struct_spinlock : struct_layout := {
    sl_members := [
      (some "lock", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [mpool_chunk]. -/
  def struct_mpool_chunk : struct_layout := {
    sl_members := [
      (some "size", it_layout size_t),
      (some "next_chunk", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [mpool_entry]. -/
  def struct_mpool_entry : struct_layout := {
    sl_members := [
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [mpool_locked_inner]. -/
  def struct_mpool_locked_inner : struct_layout := {
    sl_members := [
      (some "chunk_list", void*),
      (some "entry_list", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [mpool]. -/
  def struct_mpool : struct_layout := {
    sl_members := [
      (some "entry_size", it_layout size_t),
      (some "lock", layout_of struct_spinlock),
      (none, Layout 7 0),
      (some "locked", layout_of struct_mpool_locked_inner),
      (some "fallback", void*)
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

  /- Definition of function [mpool_add_chunk]. -/
  def impl_mpool_add_chunk (global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("p", void*),
      ("begin", void*),
      ("size", it_layout size_t)
    ],
    f_local_vars := [
      ("chunk", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_12 ;
        expr: (LocInfoE loc_72 (&(LocInfoE loc_73 ((LocInfoE loc_74 (!{PtrOp} (LocInfoE loc_75 ("p")))) at{struct_mpool} "entry_size")))) ;
        locinfo: loc_67 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_67 ((LocInfoE loc_68 (use{IntOp size_t} (LocInfoE loc_69 ("size")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_70 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_71 (i2v 0 i32)))))
        then
        locinfo: loc_64 ;
          Goto "#2"
        else
        locinfo: loc_15 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_15 ;
        LocInfoE loc_60 ("chunk") <-{ PtrOp }
          LocInfoE loc_61 (use{PtrOp} (LocInfoE loc_62 ("begin"))) ;
        locinfo: loc_16 ;
        LocInfoE loc_55 ((LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("chunk")))) at{struct_mpool_chunk} "size") <-{ IntOp size_t }
          LocInfoE loc_58 (use{IntOp size_t} (LocInfoE loc_59 ("size"))) ;
        locinfo: loc_17 ;
        expr: (LocInfoE loc_17 (Call (LocInfoE loc_50 (global_sl_lock)) [ LocInfoE loc_51 (&(LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_18 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_45 (&(LocInfoE loc_46 ((LocInfoE loc_47 (!{PtrOp} (LocInfoE loc_48 ("p")))) at{struct_mpool} "locked")))) ;
        locinfo: loc_20 ;
        LocInfoE loc_37 ((LocInfoE loc_38 (!{PtrOp} (LocInfoE loc_39 ("chunk")))) at{struct_mpool_chunk} "next_chunk") <-{ PtrOp }
          LocInfoE loc_40 (use{PtrOp} (LocInfoE loc_41 ((LocInfoE loc_42 ((LocInfoE loc_43 (!{PtrOp} (LocInfoE loc_44 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list"))) ;
        locinfo: loc_21 ;
        LocInfoE loc_31 ((LocInfoE loc_32 ((LocInfoE loc_33 (!{PtrOp} (LocInfoE loc_34 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_35 (use{PtrOp} (LocInfoE loc_36 ("chunk"))) ;
        locinfo: loc_22 ;
        expr: (LocInfoE loc_22 (Call (LocInfoE loc_26 (global_sl_unlock)) [ LocInfoE loc_27 (&(LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_23 ;
        Return (LocInfoE loc_24 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_24 (i2v 1 i32))))
      ]> (
      <[ "#2" :=
        locinfo: loc_64 ;
        Return (LocInfoE loc_65 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_65 (i2v 0 i32))))
      ]> (
      <[ "#3" :=
        locinfo: loc_15 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [mpool_free]. -/
  def impl_mpool_free (global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("p", void*),
      ("ptr", void*)
    ],
    f_local_vars := [
      ("e", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "e" <-{ PtrOp }
          LocInfoE loc_115 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ("ptr"))))) ;
        locinfo: loc_79 ;
        expr: (LocInfoE loc_79 (Call (LocInfoE loc_110 (global_sl_lock)) [ LocInfoE loc_111 (&(LocInfoE loc_112 ((LocInfoE loc_113 (!{PtrOp} (LocInfoE loc_114 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_80 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_105 (&(LocInfoE loc_106 ((LocInfoE loc_107 (!{PtrOp} (LocInfoE loc_108 ("p")))) at{struct_mpool} "locked")))) ;
        locinfo: loc_82 ;
        LocInfoE loc_97 ((LocInfoE loc_98 (!{PtrOp} (LocInfoE loc_99 ("e")))) at{struct_mpool_entry} "next") <-{ PtrOp }
          LocInfoE loc_100 (use{PtrOp} (LocInfoE loc_101 ((LocInfoE loc_102 ((LocInfoE loc_103 (!{PtrOp} (LocInfoE loc_104 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list"))) ;
        locinfo: loc_83 ;
        LocInfoE loc_91 ((LocInfoE loc_92 ((LocInfoE loc_93 (!{PtrOp} (LocInfoE loc_94 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list") <-{ PtrOp }
          LocInfoE loc_95 (use{PtrOp} (LocInfoE loc_96 ("e"))) ;
        locinfo: loc_84 ;
        expr: (LocInfoE loc_84 (Call (LocInfoE loc_86 (global_sl_unlock)) [ LocInfoE loc_87 (&(LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("p")))) at{struct_mpool} "lock"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [mpool_init]. -/
  def impl_mpool_init (global_sl_init : loc): function := {
    f_args := [
      ("p", void*),
      ("entry_size", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_121 ;
        LocInfoE loc_146 ((LocInfoE loc_147 (!{PtrOp} (LocInfoE loc_148 ("p")))) at{struct_mpool} "entry_size") <-{ IntOp size_t }
          LocInfoE loc_149 (use{IntOp size_t} (LocInfoE loc_150 ("entry_size"))) ;
        locinfo: loc_122 ;
        LocInfoE loc_141 ((LocInfoE loc_142 ((LocInfoE loc_143 (!{PtrOp} (LocInfoE loc_144 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_145 (NULL) ;
        locinfo: loc_123 ;
        LocInfoE loc_136 ((LocInfoE loc_137 ((LocInfoE loc_138 (!{PtrOp} (LocInfoE loc_139 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list") <-{ PtrOp }
          LocInfoE loc_140 (NULL) ;
        locinfo: loc_124 ;
        LocInfoE loc_132 ((LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("p")))) at{struct_mpool} "fallback") <-{ PtrOp }
          LocInfoE loc_135 (NULL) ;
        locinfo: loc_125 ;
        expr: (LocInfoE loc_125 (Call (LocInfoE loc_127 (global_sl_init)) [ LocInfoE loc_128 (&(LocInfoE loc_129 ((LocInfoE loc_130 (!{PtrOp} (LocInfoE loc_131 ("p")))) at{struct_mpool} "lock"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [mpool_init_from]. -/
  def impl_mpool_init_from (global_mpool_init global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("p", void*),
      ("from", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_153 ;
        expr: (LocInfoE loc_153 (Call (LocInfoE loc_215 (global_mpool_init)) [ LocInfoE loc_216 (use{PtrOp} (LocInfoE loc_217 ("p"))) ,
        LocInfoE loc_218 (use{IntOp size_t} (LocInfoE loc_219 ((LocInfoE loc_220 (!{PtrOp} (LocInfoE loc_221 ("from")))) at{struct_mpool} "entry_size"))) ])) ;
        locinfo: loc_154 ;
        expr: (LocInfoE loc_154 (Call (LocInfoE loc_209 (global_sl_lock)) [ LocInfoE loc_210 (&(LocInfoE loc_211 ((LocInfoE loc_212 (!{PtrOp} (LocInfoE loc_213 ("from")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_155 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_204 (&(LocInfoE loc_205 ((LocInfoE loc_206 (!{PtrOp} (LocInfoE loc_207 ("from")))) at{struct_mpool} "locked")))) ;
        locinfo: loc_157 ;
        LocInfoE loc_195 ((LocInfoE loc_196 ((LocInfoE loc_197 (!{PtrOp} (LocInfoE loc_198 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_199 (use{PtrOp} (LocInfoE loc_200 ((LocInfoE loc_201 ((LocInfoE loc_202 (!{PtrOp} (LocInfoE loc_203 ("from")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list"))) ;
        locinfo: loc_158 ;
        LocInfoE loc_186 ((LocInfoE loc_187 ((LocInfoE loc_188 (!{PtrOp} (LocInfoE loc_189 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list") <-{ PtrOp }
          LocInfoE loc_190 (use{PtrOp} (LocInfoE loc_191 ((LocInfoE loc_192 ((LocInfoE loc_193 (!{PtrOp} (LocInfoE loc_194 ("from")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list"))) ;
        locinfo: loc_159 ;
        LocInfoE loc_179 ((LocInfoE loc_180 (!{PtrOp} (LocInfoE loc_181 ("p")))) at{struct_mpool} "fallback") <-{ PtrOp }
          LocInfoE loc_182 (use{PtrOp} (LocInfoE loc_183 ((LocInfoE loc_184 (!{PtrOp} (LocInfoE loc_185 ("from")))) at{struct_mpool} "fallback"))) ;
        locinfo: loc_160 ;
        LocInfoE loc_174 ((LocInfoE loc_175 ((LocInfoE loc_176 (!{PtrOp} (LocInfoE loc_177 ("from")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_178 (NULL) ;
        locinfo: loc_161 ;
        LocInfoE loc_169 ((LocInfoE loc_170 ((LocInfoE loc_171 (!{PtrOp} (LocInfoE loc_172 ("from")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list") <-{ PtrOp }
          LocInfoE loc_173 (NULL) ;
        locinfo: loc_162 ;
        expr: (LocInfoE loc_162 (Call (LocInfoE loc_164 (global_sl_unlock)) [ LocInfoE loc_165 (&(LocInfoE loc_166 ((LocInfoE loc_167 (!{PtrOp} (LocInfoE loc_168 ("from")))) at{struct_mpool} "lock"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [mpool_init_with_fallback]. -/
  def impl_mpool_init_with_fallback (global_mpool_init : loc): function := {
    f_args := [
      ("p", void*),
      ("fallback", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_224 ;
        expr: (LocInfoE loc_224 (Call (LocInfoE loc_232 (global_mpool_init)) [ LocInfoE loc_233 (use{PtrOp} (LocInfoE loc_234 ("p"))) ,
        LocInfoE loc_235 (use{IntOp size_t} (LocInfoE loc_236 ((LocInfoE loc_237 (!{PtrOp} (LocInfoE loc_238 ("fallback")))) at{struct_mpool} "entry_size"))) ])) ;
        locinfo: loc_225 ;
        LocInfoE loc_226 ((LocInfoE loc_227 (!{PtrOp} (LocInfoE loc_228 ("p")))) at{struct_mpool} "fallback") <-{ PtrOp }
          LocInfoE loc_229 (use{PtrOp} (LocInfoE loc_230 ("fallback"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [mpool_fini]. -/
  def impl_mpool_fini (global_mpool_add_chunk global_mpool_free : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("size", it_layout size_t),
      ("ptr1", void*),
      ("ptr2", void*),
      ("entry", void*),
      ("chunk", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_340 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_340 ((LocInfoE loc_341 (use{PtrOp} (LocInfoE loc_342 ((LocInfoE loc_343 (!{PtrOp} (LocInfoE loc_344 ("p")))) at{struct_mpool} "fallback")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_345 (NULL)))
        then
        locinfo: loc_337 ;
          Goto "#8"
        else
        locinfo: loc_244 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_244 ;
        LocInfoE loc_330 ("entry") <-{ PtrOp }
          LocInfoE loc_331 (use{PtrOp} (LocInfoE loc_332 ((LocInfoE loc_333 ((LocInfoE loc_334 (!{PtrOp} (LocInfoE loc_335 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list"))) ;
        locinfo: loc_245 ;
        LocInfoE loc_324 ("chunk") <-{ PtrOp }
          LocInfoE loc_325 (use{PtrOp} (LocInfoE loc_326 ((LocInfoE loc_327 ((LocInfoE loc_328 (!{PtrOp} (LocInfoE loc_329 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list"))) ;
        locinfo: loc_246 ;
        Goto "#2"
      ]> (
      <[ "#2" :=
        locinfo: loc_320 ;
        if{IntOp i32, none}: LocInfoE loc_320 ((LocInfoE loc_321 (use{PtrOp} (LocInfoE loc_322 ("entry")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_323 (NULL)))
        then
        Goto "#3"
        else
        locinfo: loc_247 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        "ptr1" <-{ PtrOp }
          LocInfoE loc_316 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_316 (use{PtrOp} (LocInfoE loc_317 ("entry"))))) ;
        locinfo: loc_301 ;
        LocInfoE loc_311 ("entry") <-{ PtrOp }
          LocInfoE loc_312 (use{PtrOp} (LocInfoE loc_313 ((LocInfoE loc_314 (!{PtrOp} (LocInfoE loc_315 ("entry")))) at{struct_mpool_entry} "next"))) ;
        locinfo: loc_302 ;
        expr: (LocInfoE loc_302 (Call (LocInfoE loc_304 (global_mpool_free)) [ LocInfoE loc_305 (use{PtrOp} (LocInfoE loc_306 ((LocInfoE loc_307 (!{PtrOp} (LocInfoE loc_308 ("p")))) at{struct_mpool} "fallback"))) ,
        LocInfoE loc_309 (use{PtrOp} (LocInfoE loc_310 ("ptr1"))) ])) ;
        locinfo: loc_246 ;
        Goto "#2"
      ]> (
      <[ "#4" :=
        locinfo: loc_247 ;
        Goto "#5"
      ]> (
      <[ "#5" :=
        locinfo: loc_295 ;
        if{IntOp i32, none}: LocInfoE loc_295 ((LocInfoE loc_296 (use{PtrOp} (LocInfoE loc_297 ("chunk")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_298 (NULL)))
        then
        Goto "#6"
        else
        locinfo: loc_248 ;
          Goto "#7"
      ]> (
      <[ "#6" :=
        "ptr2" <-{ PtrOp }
          LocInfoE loc_291 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_291 (use{PtrOp} (LocInfoE loc_292 ("chunk"))))) ;
        "size" <-{ IntOp size_t }
          LocInfoE loc_285 (use{IntOp size_t} (LocInfoE loc_286 ((LocInfoE loc_287 (!{PtrOp} (LocInfoE loc_288 ("chunk")))) at{struct_mpool_chunk} "size"))) ;
        locinfo: loc_268 ;
        LocInfoE loc_280 ("chunk") <-{ PtrOp }
          LocInfoE loc_281 (use{PtrOp} (LocInfoE loc_282 ((LocInfoE loc_283 (!{PtrOp} (LocInfoE loc_284 ("chunk")))) at{struct_mpool_chunk} "next_chunk"))) ;
        locinfo: loc_269 ;
        expr: (LocInfoE loc_269 (Call (LocInfoE loc_271 (global_mpool_add_chunk)) [ LocInfoE loc_272 (use{PtrOp} (LocInfoE loc_273 ((LocInfoE loc_274 (!{PtrOp} (LocInfoE loc_275 ("p")))) at{struct_mpool} "fallback"))) ,
        LocInfoE loc_276 (use{PtrOp} (LocInfoE loc_277 ("ptr2"))) ,
        LocInfoE loc_278 (use{IntOp size_t} (LocInfoE loc_279 ("size"))) ])) ;
        locinfo: loc_247 ;
        Goto "#5"
      ]> (
      <[ "#7" :=
        locinfo: loc_248 ;
        LocInfoE loc_260 ((LocInfoE loc_261 ((LocInfoE loc_262 (!{PtrOp} (LocInfoE loc_263 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_264 (NULL) ;
        locinfo: loc_249 ;
        LocInfoE loc_255 ((LocInfoE loc_256 ((LocInfoE loc_257 (!{PtrOp} (LocInfoE loc_258 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list") <-{ PtrOp }
          LocInfoE loc_259 (NULL) ;
        locinfo: loc_250 ;
        LocInfoE loc_251 ((LocInfoE loc_252 (!{PtrOp} (LocInfoE loc_253 ("p")))) at{struct_mpool} "fallback") <-{ PtrOp }
          LocInfoE loc_254 (NULL) ;
        Return (VOID)
      ]> (
      <[ "#8" :=
        locinfo: loc_337 ;
        Return (VOID)
      ]> (
      <[ "#9" :=
        locinfo: loc_244 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [mpool_alloc_no_fallback]. -/
  def impl_mpool_alloc_no_fallback (global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("new_chunk", void*),
      ("entry", void*),
      ("ret", void*),
      ("chunk", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_351 ;
        expr: (LocInfoE loc_351 (Call (LocInfoE loc_484 (global_sl_lock)) [ LocInfoE loc_485 (&(LocInfoE loc_486 ((LocInfoE loc_487 (!{PtrOp} (LocInfoE loc_488 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_352 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_479 (&(LocInfoE loc_480 ((LocInfoE loc_481 (!{PtrOp} (LocInfoE loc_482 ("p")))) at{struct_mpool} "locked")))) ;
        locinfo: loc_472 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_472 ((LocInfoE loc_473 (use{PtrOp} (LocInfoE loc_474 ((LocInfoE loc_475 ((LocInfoE loc_476 (!{PtrOp} (LocInfoE loc_477 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_478 (NULL)))
        then
        Goto "#8"
        else
        locinfo: loc_355 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_355 ;
        LocInfoE loc_442 ("chunk") <-{ PtrOp }
          LocInfoE loc_443 (use{PtrOp} (LocInfoE loc_444 ((LocInfoE loc_445 ((LocInfoE loc_446 (!{PtrOp} (LocInfoE loc_447 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list"))) ;
        locinfo: loc_438 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_438 ((LocInfoE loc_439 (use{PtrOp} (LocInfoE loc_440 ("chunk")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_441 (NULL)))
        then
        locinfo: loc_433 ;
          Goto "#6"
        else
        locinfo: loc_423 ;
          Goto "#7"
      ]> (
      <[ "#2" :=
        locinfo: loc_423 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_423 ((LocInfoE loc_424 (use{IntOp size_t} (LocInfoE loc_425 ((LocInfoE loc_426 (!{PtrOp} (LocInfoE loc_427 ("p")))) at{struct_mpool} "entry_size")))) ≥{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_428 (use{IntOp size_t} (LocInfoE loc_429 ((LocInfoE loc_430 (!{PtrOp} (LocInfoE loc_431 ("chunk")))) at{struct_mpool_chunk} "size")))))
        then
        locinfo: loc_374 ;
          Goto "#4"
        else
        locinfo: loc_384 ;
          Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_358 ;
        LocInfoE loc_370 ("ret") <-{ PtrOp }
          LocInfoE loc_371 (use{PtrOp} (LocInfoE loc_372 ("chunk"))) ;
        locinfo: loc_359 ;
        Goto "exit"
      ]> (
      <[ "#4" :=
        locinfo: loc_374 ;
        LocInfoE loc_375 ((LocInfoE loc_376 ((LocInfoE loc_377 (!{PtrOp} (LocInfoE loc_378 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_379 (use{PtrOp} (LocInfoE loc_380 ((LocInfoE loc_381 (!{PtrOp} (LocInfoE loc_382 ("chunk")))) at{struct_mpool_chunk} "next_chunk"))) ;
        locinfo: loc_358 ;
        Goto "#3"
      ]> (
      <[ "#5" :=
        locinfo: loc_384 ;
        LocInfoE loc_413 ("new_chunk") <-{ PtrOp }
          LocInfoE loc_414 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_415 ((LocInfoE loc_416 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_417 (use{PtrOp} (LocInfoE loc_418 ("chunk")))))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_419 (use{IntOp size_t} (LocInfoE loc_420 ((LocInfoE loc_421 (!{PtrOp} (LocInfoE loc_422 ("p")))) at{struct_mpool} "entry_size"))))))) ;
        locinfo: loc_385 ;
        LocInfoE loc_406 ((LocInfoE loc_407 (!{PtrOp} (LocInfoE loc_408 ("new_chunk")))) at{struct_mpool_chunk} "next_chunk") <-{ PtrOp }
          LocInfoE loc_409 (use{PtrOp} (LocInfoE loc_410 ((LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("chunk")))) at{struct_mpool_chunk} "next_chunk"))) ;
        locinfo: loc_386 ;
        LocInfoE loc_394 ((LocInfoE loc_395 (!{PtrOp} (LocInfoE loc_396 ("new_chunk")))) at{struct_mpool_chunk} "size") <-{ IntOp size_t }
          LocInfoE loc_397 ((LocInfoE loc_398 (use{IntOp size_t} (LocInfoE loc_399 ((LocInfoE loc_400 (!{PtrOp} (LocInfoE loc_401 ("chunk")))) at{struct_mpool_chunk} "size")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_402 (use{IntOp size_t} (LocInfoE loc_403 ((LocInfoE loc_404 (!{PtrOp} (LocInfoE loc_405 ("p")))) at{struct_mpool} "entry_size"))))) ;
        locinfo: loc_387 ;
        LocInfoE loc_388 ((LocInfoE loc_389 ((LocInfoE loc_390 (!{PtrOp} (LocInfoE loc_391 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list") <-{ PtrOp }
          LocInfoE loc_392 (use{PtrOp} (LocInfoE loc_393 ("new_chunk"))) ;
        locinfo: loc_358 ;
        Goto "#3"
      ]> (
      <[ "#6" :=
        locinfo: loc_433 ;
        LocInfoE loc_435 ("ret") <-{ PtrOp } LocInfoE loc_436 (NULL) ;
        locinfo: loc_434 ;
        Goto "exit"
      ]> (
      <[ "#7" :=
        locinfo: loc_423 ;
        Goto "#2"
      ]> (
      <[ "#8" :=
        "entry" <-{ PtrOp }
          LocInfoE loc_464 (use{PtrOp} (LocInfoE loc_465 ((LocInfoE loc_466 ((LocInfoE loc_467 (!{PtrOp} (LocInfoE loc_468 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list"))) ;
        locinfo: loc_450 ;
        LocInfoE loc_456 ((LocInfoE loc_457 ((LocInfoE loc_458 (!{PtrOp} (LocInfoE loc_459 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "entry_list") <-{ PtrOp }
          LocInfoE loc_460 (use{PtrOp} (LocInfoE loc_461 ((LocInfoE loc_462 (!{PtrOp} (LocInfoE loc_463 ("entry")))) at{struct_mpool_entry} "next"))) ;
        locinfo: loc_451 ;
        LocInfoE loc_453 ("ret") <-{ PtrOp }
          LocInfoE loc_454 (use{PtrOp} (LocInfoE loc_455 ("entry"))) ;
        locinfo: loc_452 ;
        Goto "exit"
      ]> (
      <[ "#9" :=
        locinfo: loc_355 ;
        Goto "#1"
      ]> (
      <[ "exit" :=
        locinfo: loc_360 ;
        expr: (LocInfoE loc_360 (Call (LocInfoE loc_365 (global_sl_unlock)) [ LocInfoE loc_366 (&(LocInfoE loc_367 ((LocInfoE loc_368 (!{PtrOp} (LocInfoE loc_369 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_361 ;
        Return (LocInfoE loc_362 (use{PtrOp} (LocInfoE loc_363 ("ret"))))
      ]> ∅))))))))))
    )
  }

  /- Definition of function [mpool_alloc]. -/
  def impl_mpool_alloc (global_mpool_alloc_no_fallback : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "ret" <-{ PtrOp }
          LocInfoE loc_539 (Call (LocInfoE loc_541 (global_mpool_alloc_no_fallback)) [ LocInfoE loc_542 (use{PtrOp} (LocInfoE loc_543 ("p"))) ]) ;
        locinfo: loc_535 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_535 ((LocInfoE loc_536 (use{PtrOp} (LocInfoE loc_537 ("ret")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_538 (NULL)))
        then
        locinfo: loc_531 ;
          Goto "#8"
        else
        locinfo: loc_493 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_493 ;
        LocInfoE loc_525 ("p") <-{ PtrOp }
          LocInfoE loc_526 (use{PtrOp} (LocInfoE loc_527 ((LocInfoE loc_528 (!{PtrOp} (LocInfoE loc_529 ("p")))) at{struct_mpool} "fallback"))) ;
        locinfo: loc_494 ;
        Goto "#2"
      ]> (
      <[ "#2" :=
        locinfo: loc_521 ;
        if{IntOp i32, none}: LocInfoE loc_521 ((LocInfoE loc_522 (use{PtrOp} (LocInfoE loc_523 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_524 (NULL)))
        then
        locinfo: loc_498 ;
          Goto "#3"
        else
        locinfo: loc_495 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_498 ;
        LocInfoE loc_515 ("ret") <-{ PtrOp }
          LocInfoE loc_516 (Call (LocInfoE loc_518 (global_mpool_alloc_no_fallback)) [ LocInfoE loc_519 (use{PtrOp} (LocInfoE loc_520 ("p"))) ]) ;
        locinfo: loc_511 ;
        if{IntOp i32, some "#5"}: LocInfoE loc_511 ((LocInfoE loc_512 (use{PtrOp} (LocInfoE loc_513 ("ret")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_514 (NULL)))
        then
        locinfo: loc_507 ;
          Goto "#6"
        else
        locinfo: loc_500 ;
          Goto "#7"
      ]> (
      <[ "#4" :=
        locinfo: loc_495 ;
        Return (LocInfoE loc_496 (NULL))
      ]> (
      <[ "#5" :=
        locinfo: loc_500 ;
        LocInfoE loc_501 ("p") <-{ PtrOp }
          LocInfoE loc_502 (use{PtrOp} (LocInfoE loc_503 ((LocInfoE loc_504 (!{PtrOp} (LocInfoE loc_505 ("p")))) at{struct_mpool} "fallback"))) ;
        locinfo: loc_494 ;
        Goto "#2"
      ]> (
      <[ "#6" :=
        locinfo: loc_507 ;
        Return (LocInfoE loc_508 (use{PtrOp} (LocInfoE loc_509 ("ret"))))
      ]> (
      <[ "#7" :=
        locinfo: loc_500 ;
        Goto "#5"
      ]> (
      <[ "#8" :=
        locinfo: loc_531 ;
        Return (LocInfoE loc_532 (use{PtrOp} (LocInfoE loc_533 ("ret"))))
      ]> (
      <[ "#9" :=
        locinfo: loc_493 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [mpool_alloc_contiguous_no_fallback]. -/
  def impl_mpool_alloc_contiguous_no_fallback (global_round_pointer_up global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("p", void*),
      ("count", it_layout size_t),
      ("align", it_layout size_t)
    ],
    f_local_vars := [
      ("prev", void*),
      ("before_start", it_layout size_t),
      ("chunk_next", void*),
      ("new_chunk", void*),
      ("start", void*),
      ("ret", void*),
      ("chunk_size", it_layout size_t),
      ("chunk", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "ret" <-{ PtrOp } LocInfoE loc_775 (NULL) ;
        locinfo: loc_550 ;
        LocInfoE loc_767 ("align") <-{ IntOp size_t }
          LocInfoE loc_768 ((LocInfoE loc_769 (use{IntOp size_t} (LocInfoE loc_770 ("align")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_771 (use{IntOp size_t} (LocInfoE loc_772 ((LocInfoE loc_773 (!{PtrOp} (LocInfoE loc_774 ("p")))) at{struct_mpool} "entry_size"))))) ;
        locinfo: loc_551 ;
        expr: (LocInfoE loc_551 (Call (LocInfoE loc_762 (global_sl_lock)) [ LocInfoE loc_763 (&(LocInfoE loc_764 ((LocInfoE loc_765 (!{PtrOp} (LocInfoE loc_766 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_552 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_757 (&(LocInfoE loc_758 ((LocInfoE loc_759 (!{PtrOp} (LocInfoE loc_760 ("p")))) at{struct_mpool} "locked")))) ;
        locinfo: loc_554 ;
        LocInfoE loc_751 ("prev") <-{ PtrOp }
          LocInfoE loc_752 (&(LocInfoE loc_753 ((LocInfoE loc_754 ((LocInfoE loc_755 (!{PtrOp} (LocInfoE loc_756 ("p")))) at{struct_mpool} "locked")) at{struct_mpool_locked_inner} "chunk_list"))) ;
        locinfo: loc_555 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_745 ;
        if{IntOp i32, none}: LocInfoE loc_745 ((LocInfoE loc_746 (use{PtrOp} (LocInfoE loc_748 (!{PtrOp} (LocInfoE loc_749 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_750 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_556 ;
          Goto "#3"
      ]> (
      <[ "#10" :=
        locinfo: loc_625 ;
        LocInfoE loc_627 (!{PtrOp} (LocInfoE loc_628 ("prev"))) <-{ PtrOp }
          LocInfoE loc_629 (use{PtrOp} (LocInfoE loc_630 ("chunk_next"))) ;
        locinfo: loc_617 ;
        Goto "#6"
      ]> (
      <[ "#11" :=
        locinfo: loc_632 ;
        LocInfoE loc_662 ("new_chunk") <-{ PtrOp }
          LocInfoE loc_663 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_664 ((LocInfoE loc_665 (use{PtrOp} (LocInfoE loc_666 ("start")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_667 ((LocInfoE loc_668 (use{IntOp size_t} (LocInfoE loc_669 ("count")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_670 (use{IntOp size_t} (LocInfoE loc_671 ((LocInfoE loc_672 (!{PtrOp} (LocInfoE loc_673 ("p")))) at{struct_mpool} "entry_size"))))))))) ;
        locinfo: loc_633 ;
        LocInfoE loc_646 ((LocInfoE loc_647 (!{PtrOp} (LocInfoE loc_648 ("new_chunk")))) at{struct_mpool_chunk} "size") <-{ IntOp size_t }
          LocInfoE loc_649 ((LocInfoE loc_650 (use{IntOp size_t} (LocInfoE loc_651 ("chunk_size")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_652 ((LocInfoE loc_653 (use{IntOp size_t} (LocInfoE loc_654 ("before_start")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_655 ((LocInfoE loc_656 (use{IntOp size_t} (LocInfoE loc_657 ("count")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_658 (use{IntOp size_t} (LocInfoE loc_659 ((LocInfoE loc_660 (!{PtrOp} (LocInfoE loc_661 ("p")))) at{struct_mpool} "entry_size"))))))))) ;
        locinfo: loc_634 ;
        LocInfoE loc_641 ((LocInfoE loc_642 (!{PtrOp} (LocInfoE loc_643 ("new_chunk")))) at{struct_mpool_chunk} "next_chunk") <-{ PtrOp }
          LocInfoE loc_644 (use{PtrOp} (LocInfoE loc_645 ("chunk_next"))) ;
        locinfo: loc_635 ;
        LocInfoE loc_637 (!{PtrOp} (LocInfoE loc_638 ("prev"))) <-{ PtrOp }
          LocInfoE loc_639 (use{PtrOp} (LocInfoE loc_640 ("new_chunk"))) ;
        locinfo: loc_617 ;
        Goto "#6"
      ]> (
      <[ "#12" :=
        locinfo: loc_575 ;
        Goto "#4"
      ]> (
      <[ "#2" :=
        "chunk" <-{ PtrOp }
          LocInfoE loc_739 (use{PtrOp} (LocInfoE loc_741 (!{PtrOp} (LocInfoE loc_742 ("prev"))))) ;
        locinfo: loc_571 ;
        annot: (LearnAlignmentAnnot) ;
        expr: (LocInfoE loc_735 (&(LocInfoE loc_737 (!{PtrOp} (LocInfoE loc_738 ("chunk")))))) ;
        locinfo: loc_573 ;
        expr: (LocInfoE loc_573 (Call (LocInfoE loc_727 (global_round_pointer_up)) [ LocInfoE loc_728 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_729 (use{PtrOp} (LocInfoE loc_730 ("chunk"))))) ,
        LocInfoE loc_731 (use{IntOp size_t} (LocInfoE loc_732 ("align"))) ,
        LocInfoE loc_733 (&(LocInfoE loc_734 ("before_start"))) ])) ;
        locinfo: loc_711 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_711 ((LocInfoE loc_712 ((LocInfoE loc_713 (use{IntOp size_t} (LocInfoE loc_714 ("before_start")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_715 ((LocInfoE loc_716 (use{IntOp size_t} (LocInfoE loc_717 ("count")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_718 (use{IntOp size_t} (LocInfoE loc_719 ((LocInfoE loc_720 (!{PtrOp} (LocInfoE loc_721 ("p")))) at{struct_mpool} "entry_size")))))))) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_722 (use{IntOp size_t} (LocInfoE loc_723 ((LocInfoE loc_724 (!{PtrOp} (LocInfoE loc_725 ("chunk")))) at{struct_mpool_chunk} "size")))))
        then
        Goto "#5"
        else
        locinfo: loc_575 ;
          Goto "#12"
      ]> (
      <[ "#3" :=
        locinfo: loc_556 ;
        expr: (LocInfoE loc_556 (Call (LocInfoE loc_561 (global_sl_unlock)) [ LocInfoE loc_562 (&(LocInfoE loc_563 ((LocInfoE loc_564 (!{PtrOp} (LocInfoE loc_565 ("p")))) at{struct_mpool} "lock"))) ])) ;
        locinfo: loc_557 ;
        Return (LocInfoE loc_558 (use{PtrOp} (LocInfoE loc_559 ("ret"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_575 ;
        LocInfoE loc_576 ("prev") <-{ PtrOp }
          LocInfoE loc_577 (&(LocInfoE loc_578 ((LocInfoE loc_579 (!{PtrOp} (LocInfoE loc_580 ("chunk")))) at{struct_mpool_chunk} "next_chunk"))) ;
        locinfo: loc_555 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        "chunk_size" <-{ IntOp size_t }
          LocInfoE loc_704 (use{IntOp size_t} (LocInfoE loc_705 ((LocInfoE loc_706 (!{PtrOp} (LocInfoE loc_707 ("chunk")))) at{struct_mpool_chunk} "size"))) ;
        "chunk_next" <-{ PtrOp }
          LocInfoE loc_698 (use{PtrOp} (LocInfoE loc_699 ((LocInfoE loc_700 (!{PtrOp} (LocInfoE loc_701 ("chunk")))) at{struct_mpool_chunk} "next_chunk"))) ;
        locinfo: loc_584 ;
        annot: (ToUninit) ;
        expr: (LocInfoE loc_694 (&(LocInfoE loc_696 (!{PtrOp} (LocInfoE loc_697 ("chunk")))))) ;
        locinfo: loc_586 ;
        LocInfoE loc_687 ("start") <-{ PtrOp }
          LocInfoE loc_688 ((LocInfoE loc_689 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_690 (use{PtrOp} (LocInfoE loc_691 ("chunk")))))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_692 (use{IntOp size_t} (LocInfoE loc_693 ("before_start"))))) ;
        locinfo: loc_674 ;
        if{IntOp i32, some "#6"}: LocInfoE loc_674 ((LocInfoE loc_675 ((LocInfoE loc_676 (use{IntOp size_t} (LocInfoE loc_677 ("before_start")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_678 ((LocInfoE loc_679 (use{IntOp size_t} (LocInfoE loc_680 ("count")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_681 (use{IntOp size_t} (LocInfoE loc_682 ((LocInfoE loc_683 (!{PtrOp} (LocInfoE loc_684 ("p")))) at{struct_mpool} "entry_size")))))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_685 (use{IntOp size_t} (LocInfoE loc_686 ("chunk_size")))))
        then
        locinfo: loc_625 ;
          Goto "#10"
        else
        locinfo: loc_632 ;
          Goto "#11"
      ]> (
      <[ "#6" :=
        locinfo: loc_617 ;
        if{IntOp i32, some "#7"}: LocInfoE loc_617 ((LocInfoE loc_618 (use{IntOp size_t} (LocInfoE loc_619 ("before_start")))) ≥{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_620 (use{IntOp size_t} (LocInfoE loc_621 ((LocInfoE loc_622 (!{PtrOp} (LocInfoE loc_623 ("p")))) at{struct_mpool} "entry_size")))))
        then
        locinfo: loc_596 ;
          Goto "#8"
        else
        locinfo: loc_589 ;
          Goto "#9"
      ]> (
      <[ "#7" :=
        locinfo: loc_589 ;
        LocInfoE loc_591 ("ret") <-{ PtrOp }
          LocInfoE loc_592 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_593 (use{PtrOp} (LocInfoE loc_594 ("start"))))) ;
        locinfo: loc_556 ;
        Goto "#3"
      ]> (
      <[ "#8" :=
        locinfo: loc_596 ;
        LocInfoE loc_609 ((LocInfoE loc_610 (!{PtrOp} (LocInfoE loc_611 ("chunk")))) at{struct_mpool_chunk} "next_chunk") <-{ PtrOp }
          LocInfoE loc_612 (use{PtrOp} (LocInfoE loc_614 (!{PtrOp} (LocInfoE loc_615 ("prev"))))) ;
        locinfo: loc_597 ;
        LocInfoE loc_605 (!{PtrOp} (LocInfoE loc_606 ("prev"))) <-{ PtrOp }
          LocInfoE loc_607 (use{PtrOp} (LocInfoE loc_608 ("chunk"))) ;
        locinfo: loc_598 ;
        LocInfoE loc_599 ((LocInfoE loc_600 (!{PtrOp} (LocInfoE loc_601 ("chunk")))) at{struct_mpool_chunk} "size") <-{ IntOp size_t }
          LocInfoE loc_602 (use{IntOp size_t} (LocInfoE loc_603 ("before_start"))) ;
        locinfo: loc_589 ;
        Goto "#7"
      ]> (
      <[ "#9" :=
        locinfo: loc_589 ;
        Goto "#7"
      ]> ∅))))))))))))
    )
  }

  /- Definition of function [mpool_alloc_contiguous]. -/
  def impl_mpool_alloc_contiguous (global_mpool_alloc_contiguous_no_fallback : loc): function := {
    f_args := [
      ("p", void*),
      ("count", it_layout size_t),
      ("align", it_layout size_t)
    ],
    f_local_vars := [
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "ret" <-{ PtrOp }
          LocInfoE loc_832 (Call (LocInfoE loc_834 (global_mpool_alloc_contiguous_no_fallback)) [ LocInfoE loc_835 (use{PtrOp} (LocInfoE loc_836 ("p"))) ,
          LocInfoE loc_837 (use{IntOp size_t} (LocInfoE loc_838 ("count"))) ,
          LocInfoE loc_839 (use{IntOp size_t} (LocInfoE loc_840 ("align"))) ]) ;
        locinfo: loc_828 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_828 ((LocInfoE loc_829 (use{PtrOp} (LocInfoE loc_830 ("ret")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_831 (NULL)))
        then
        locinfo: loc_824 ;
          Goto "#8"
        else
        locinfo: loc_782 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_782 ;
        LocInfoE loc_818 ("p") <-{ PtrOp }
          LocInfoE loc_819 (use{PtrOp} (LocInfoE loc_820 ((LocInfoE loc_821 (!{PtrOp} (LocInfoE loc_822 ("p")))) at{struct_mpool} "fallback"))) ;
        locinfo: loc_783 ;
        Goto "#2"
      ]> (
      <[ "#2" :=
        locinfo: loc_814 ;
        if{IntOp i32, none}: LocInfoE loc_814 ((LocInfoE loc_815 (use{PtrOp} (LocInfoE loc_816 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_817 (NULL)))
        then
        locinfo: loc_787 ;
          Goto "#3"
        else
        locinfo: loc_784 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_787 ;
        LocInfoE loc_804 ("ret") <-{ PtrOp }
          LocInfoE loc_805 (Call (LocInfoE loc_807 (global_mpool_alloc_contiguous_no_fallback)) [ LocInfoE loc_808 (use{PtrOp} (LocInfoE loc_809 ("p"))) ,
          LocInfoE loc_810 (use{IntOp size_t} (LocInfoE loc_811 ("count"))) ,
          LocInfoE loc_812 (use{IntOp size_t} (LocInfoE loc_813 ("align"))) ]) ;
        locinfo: loc_800 ;
        if{IntOp i32, some "#5"}: LocInfoE loc_800 ((LocInfoE loc_801 (use{PtrOp} (LocInfoE loc_802 ("ret")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_803 (NULL)))
        then
        locinfo: loc_796 ;
          Goto "#6"
        else
        locinfo: loc_789 ;
          Goto "#7"
      ]> (
      <[ "#4" :=
        locinfo: loc_784 ;
        Return (LocInfoE loc_785 (NULL))
      ]> (
      <[ "#5" :=
        locinfo: loc_789 ;
        LocInfoE loc_790 ("p") <-{ PtrOp }
          LocInfoE loc_791 (use{PtrOp} (LocInfoE loc_792 ((LocInfoE loc_793 (!{PtrOp} (LocInfoE loc_794 ("p")))) at{struct_mpool} "fallback"))) ;
        locinfo: loc_783 ;
        Goto "#2"
      ]> (
      <[ "#6" :=
        locinfo: loc_796 ;
        Return (LocInfoE loc_797 (use{PtrOp} (LocInfoE loc_798 ("ret"))))
      ]> (
      <[ "#7" :=
        locinfo: loc_789 ;
        Goto "#5"
      ]> (
      <[ "#8" :=
        locinfo: loc_824 ;
        Return (LocInfoE loc_825 (use{PtrOp} (LocInfoE loc_826 ("ret"))))
      ]> (
      <[ "#9" :=
        locinfo: loc_782 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }
end code
end RefinedCExamples.examples.mpool.generated_code
