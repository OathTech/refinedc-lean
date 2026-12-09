From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/intptr.c]. *)
Section code.
  Definition file_0 : string := "examples/intptr.c".
  Definition file_1 : string := "include/refinedc.h".
  Definition loc_2 : location_info := LocationInfo file_1 89 2 89 47.
  Definition loc_3 : location_info := LocationInfo file_1 89 9 89 46.
  Definition loc_4 : location_info := LocationInfo file_1 89 9 89 32.
  Definition loc_5 : location_info := LocationInfo file_1 89 33 89 37.
  Definition loc_6 : location_info := LocationInfo file_1 89 33 89 37.
  Definition loc_7 : location_info := LocationInfo file_1 89 39 89 45.
  Definition loc_8 : location_info := LocationInfo file_1 89 39 89 45.
  Definition loc_11 : location_info := LocationInfo file_0 136 2 136 30.
  Definition loc_12 : location_info := LocationInfo file_0 138 2 138 11.
  Definition loc_13 : location_info := LocationInfo file_0 138 9 138 10.
  Definition loc_14 : location_info := LocationInfo file_0 138 9 138 10.
  Definition loc_15 : location_info := LocationInfo file_0 136 16 136 29.
  Definition loc_16 : location_info := LocationInfo file_0 136 28 136 29.
  Definition loc_17 : location_info := LocationInfo file_0 136 28 136 29.
  Definition loc_22 : location_info := LocationInfo file_0 146 2 146 30.
  Definition loc_23 : location_info := LocationInfo file_0 147 2 147 11.
  Definition loc_24 : location_info := LocationInfo file_0 147 9 147 10.
  Definition loc_25 : location_info := LocationInfo file_0 147 9 147 10.
  Definition loc_26 : location_info := LocationInfo file_0 146 16 146 29.
  Definition loc_27 : location_info := LocationInfo file_0 146 28 146 29.
  Definition loc_28 : location_info := LocationInfo file_0 146 28 146 29.
  Definition loc_33 : location_info := LocationInfo file_0 155 2 155 30.
  Definition loc_34 : location_info := LocationInfo file_0 156 2 156 15.
  Definition loc_35 : location_info := LocationInfo file_0 156 9 156 14.
  Definition loc_36 : location_info := LocationInfo file_0 156 9 156 10.
  Definition loc_37 : location_info := LocationInfo file_0 156 9 156 10.
  Definition loc_38 : location_info := LocationInfo file_0 156 13 156 14.
  Definition loc_39 : location_info := LocationInfo file_0 155 16 155 29.
  Definition loc_40 : location_info := LocationInfo file_0 155 28 155 29.
  Definition loc_41 : location_info := LocationInfo file_0 155 28 155 29.
  Definition loc_46 : location_info := LocationInfo file_0 164 2 164 32.
  Definition loc_47 : location_info := LocationInfo file_0 165 2 165 32.
  Definition loc_48 : location_info := LocationInfo file_0 167 2 169 3.
  Definition loc_49 : location_info := LocationInfo file_0 171 2 171 12.
  Definition loc_50 : location_info := LocationInfo file_0 171 9 171 11.
  Definition loc_51 : location_info := LocationInfo file_0 171 9 171 11.
  Definition loc_52 : location_info := LocationInfo file_0 167 14 169 3.
  Definition loc_53 : location_info := LocationInfo file_0 168 4 168 14.
  Definition loc_54 : location_info := LocationInfo file_0 168 11 168 13.
  Definition loc_55 : location_info := LocationInfo file_0 168 11 168 13.
  Definition loc_56 : location_info := LocationInfo file_0 167 2 169 3.
  Definition loc_57 : location_info := LocationInfo file_0 167 5 167 13.
  Definition loc_58 : location_info := LocationInfo file_0 167 5 167 7.
  Definition loc_59 : location_info := LocationInfo file_0 167 5 167 7.
  Definition loc_60 : location_info := LocationInfo file_0 167 11 167 13.
  Definition loc_61 : location_info := LocationInfo file_0 167 11 167 13.
  Definition loc_62 : location_info := LocationInfo file_0 165 17 165 31.
  Definition loc_63 : location_info := LocationInfo file_0 165 29 165 31.
  Definition loc_64 : location_info := LocationInfo file_0 165 29 165 31.
  Definition loc_67 : location_info := LocationInfo file_0 164 17 164 31.
  Definition loc_68 : location_info := LocationInfo file_0 164 29 164 31.
  Definition loc_69 : location_info := LocationInfo file_0 164 29 164 31.
  Definition loc_74 : location_info := LocationInfo file_0 179 2 179 32.
  Definition loc_75 : location_info := LocationInfo file_0 180 2 180 32.
  Definition loc_76 : location_info := LocationInfo file_0 182 2 184 3.
  Definition loc_77 : location_info := LocationInfo file_0 186 2 186 12.
  Definition loc_78 : location_info := LocationInfo file_0 186 9 186 11.
  Definition loc_79 : location_info := LocationInfo file_0 186 9 186 11.
  Definition loc_80 : location_info := LocationInfo file_0 182 14 184 3.
  Definition loc_81 : location_info := LocationInfo file_0 183 4 183 14.
  Definition loc_82 : location_info := LocationInfo file_0 183 11 183 13.
  Definition loc_83 : location_info := LocationInfo file_0 183 11 183 13.
  Definition loc_84 : location_info := LocationInfo file_0 182 2 184 3.
  Definition loc_85 : location_info := LocationInfo file_0 182 5 182 13.
  Definition loc_86 : location_info := LocationInfo file_0 182 5 182 7.
  Definition loc_87 : location_info := LocationInfo file_0 182 5 182 7.
  Definition loc_88 : location_info := LocationInfo file_0 182 11 182 13.
  Definition loc_89 : location_info := LocationInfo file_0 182 11 182 13.
  Definition loc_90 : location_info := LocationInfo file_0 180 17 180 31.
  Definition loc_91 : location_info := LocationInfo file_0 180 29 180 31.
  Definition loc_92 : location_info := LocationInfo file_0 180 29 180 31.
  Definition loc_95 : location_info := LocationInfo file_0 179 17 179 31.
  Definition loc_96 : location_info := LocationInfo file_0 179 29 179 31.
  Definition loc_97 : location_info := LocationInfo file_0 179 29 179 31.
  Definition loc_102 : location_info := LocationInfo file_0 194 2 194 12.
  Definition loc_103 : location_info := LocationInfo file_0 195 2 195 12.
  Definition loc_104 : location_info := LocationInfo file_0 196 2 196 30.
  Definition loc_105 : location_info := LocationInfo file_0 197 2 197 30.
  Definition loc_106 : location_info := LocationInfo file_0 199 2 200 18.
  Definition loc_107 : location_info := LocationInfo file_0 202 2 203 43.
  Definition loc_108 : location_info := LocationInfo file_0 202 13 202 49.
  Definition loc_109 : location_info := LocationInfo file_0 202 15 202 31.
  Definition loc_110 : location_info := LocationInfo file_0 202 32 202 47.
  Definition loc_111 : location_info := LocationInfo file_0 202 39 202 45.
  Definition loc_112 : location_info := LocationInfo file_0 202 39 202 40.
  Definition loc_113 : location_info := LocationInfo file_0 202 39 202 40.
  Definition loc_114 : location_info := LocationInfo file_0 202 44 202 45.
  Definition loc_115 : location_info := LocationInfo file_0 202 22 202 29.
  Definition loc_116 : location_info := LocationInfo file_0 202 22 202 23.
  Definition loc_117 : location_info := LocationInfo file_0 202 22 202 23.
  Definition loc_118 : location_info := LocationInfo file_0 202 27 202 29.
  Definition loc_119 : location_info := LocationInfo file_0 203 7 203 43.
  Definition loc_120 : location_info := LocationInfo file_0 203 9 203 25.
  Definition loc_121 : location_info := LocationInfo file_0 203 26 203 41.
  Definition loc_122 : location_info := LocationInfo file_0 203 33 203 39.
  Definition loc_123 : location_info := LocationInfo file_0 203 33 203 34.
  Definition loc_124 : location_info := LocationInfo file_0 203 33 203 34.
  Definition loc_125 : location_info := LocationInfo file_0 203 38 203 39.
  Definition loc_126 : location_info := LocationInfo file_0 203 16 203 23.
  Definition loc_127 : location_info := LocationInfo file_0 203 16 203 17.
  Definition loc_128 : location_info := LocationInfo file_0 203 16 203 17.
  Definition loc_129 : location_info := LocationInfo file_0 203 21 203 23.
  Definition loc_130 : location_info := LocationInfo file_0 202 6 202 11.
  Definition loc_131 : location_info := LocationInfo file_0 202 6 202 7.
  Definition loc_132 : location_info := LocationInfo file_0 202 6 202 7.
  Definition loc_133 : location_info := LocationInfo file_0 202 10 202 11.
  Definition loc_134 : location_info := LocationInfo file_0 202 10 202 11.
  Definition loc_135 : location_info := LocationInfo file_0 199 13 199 24.
  Definition loc_136 : location_info := LocationInfo file_0 199 15 199 22.
  Definition loc_137 : location_info := LocationInfo file_0 199 15 199 16.
  Definition loc_138 : location_info := LocationInfo file_0 199 19 199 21.
  Definition loc_139 : location_info := LocationInfo file_0 200 7 200 18.
  Definition loc_140 : location_info := LocationInfo file_0 200 9 200 16.
  Definition loc_141 : location_info := LocationInfo file_0 200 9 200 10.
  Definition loc_142 : location_info := LocationInfo file_0 200 13 200 15.
  Definition loc_143 : location_info := LocationInfo file_0 199 6 199 11.
  Definition loc_144 : location_info := LocationInfo file_0 199 6 199 7.
  Definition loc_145 : location_info := LocationInfo file_0 199 6 199 7.
  Definition loc_146 : location_info := LocationInfo file_0 199 10 199 11.
  Definition loc_147 : location_info := LocationInfo file_0 199 10 199 11.
  Definition loc_148 : location_info := LocationInfo file_0 197 16 197 29.
  Definition loc_149 : location_info := LocationInfo file_0 197 27 197 29.
  Definition loc_150 : location_info := LocationInfo file_0 197 28 197 29.
  Definition loc_153 : location_info := LocationInfo file_0 196 16 196 29.
  Definition loc_154 : location_info := LocationInfo file_0 196 27 196 29.
  Definition loc_155 : location_info := LocationInfo file_0 196 28 196 29.
  Definition loc_158 : location_info := LocationInfo file_0 195 10 195 11.
  Definition loc_161 : location_info := LocationInfo file_0 194 10 194 11.
  Definition loc_166 : location_info := LocationInfo file_0 213 2 213 30.
  Definition loc_167 : location_info := LocationInfo file_0 214 2 214 22.
  Definition loc_168 : location_info := LocationInfo file_0 215 2 215 11.
  Definition loc_169 : location_info := LocationInfo file_0 215 9 215 10.
  Definition loc_170 : location_info := LocationInfo file_0 215 9 215 10.
  Definition loc_171 : location_info := LocationInfo file_0 214 12 214 21.
  Definition loc_172 : location_info := LocationInfo file_0 214 20 214 21.
  Definition loc_173 : location_info := LocationInfo file_0 214 20 214 21.
  Definition loc_176 : location_info := LocationInfo file_0 213 16 213 29.
  Definition loc_177 : location_info := LocationInfo file_0 213 28 213 29.
  Definition loc_178 : location_info := LocationInfo file_0 213 28 213 29.
  Definition loc_183 : location_info := LocationInfo file_0 224 2 224 30.
  Definition loc_184 : location_info := LocationInfo file_0 225 2 225 28.
  Definition loc_185 : location_info := LocationInfo file_0 226 2 226 11.
  Definition loc_186 : location_info := LocationInfo file_0 226 9 226 10.
  Definition loc_187 : location_info := LocationInfo file_0 226 9 226 10.
  Definition loc_188 : location_info := LocationInfo file_0 225 12 225 27.
  Definition loc_189 : location_info := LocationInfo file_0 225 20 225 27.
  Definition loc_190 : location_info := LocationInfo file_0 225 21 225 22.
  Definition loc_191 : location_info := LocationInfo file_0 225 21 225 22.
  Definition loc_192 : location_info := LocationInfo file_0 225 25 225 26.
  Definition loc_195 : location_info := LocationInfo file_0 224 16 224 29.
  Definition loc_196 : location_info := LocationInfo file_0 224 28 224 29.
  Definition loc_197 : location_info := LocationInfo file_0 224 28 224 29.
  Definition loc_202 : location_info := LocationInfo file_0 234 2 234 30.
  Definition loc_203 : location_info := LocationInfo file_0 235 2 235 22.
  Definition loc_204 : location_info := LocationInfo file_0 236 2 236 29.
  Definition loc_205 : location_info := LocationInfo file_0 236 9 236 28.
  Definition loc_206 : location_info := LocationInfo file_0 236 9 236 22.
  Definition loc_207 : location_info := LocationInfo file_0 236 9 236 22.
  Definition loc_208 : location_info := LocationInfo file_0 236 23 236 24.
  Definition loc_209 : location_info := LocationInfo file_0 236 23 236 24.
  Definition loc_210 : location_info := LocationInfo file_0 236 26 236 27.
  Definition loc_211 : location_info := LocationInfo file_0 236 26 236 27.
  Definition loc_212 : location_info := LocationInfo file_0 235 16 235 21.
  Definition loc_213 : location_info := LocationInfo file_0 235 16 235 17.
  Definition loc_214 : location_info := LocationInfo file_0 235 16 235 17.
  Definition loc_215 : location_info := LocationInfo file_0 235 20 235 21.
  Definition loc_218 : location_info := LocationInfo file_0 234 16 234 29.
  Definition loc_219 : location_info := LocationInfo file_0 234 28 234 29.
  Definition loc_220 : location_info := LocationInfo file_0 234 28 234 29.
  Definition loc_225 : location_info := LocationInfo file_0 245 2 245 30.
  Definition loc_226 : location_info := LocationInfo file_0 246 2 246 20.
  Definition loc_227 : location_info := LocationInfo file_0 247 2 247 13.
  Definition loc_228 : location_info := LocationInfo file_0 248 2 248 11.
  Definition loc_229 : location_info := LocationInfo file_0 248 9 248 10.
  Definition loc_230 : location_info := LocationInfo file_0 248 9 248 10.
  Definition loc_231 : location_info := LocationInfo file_0 247 10 247 12.
  Definition loc_232 : location_info := LocationInfo file_0 247 10 247 12.
  Definition loc_233 : location_info := LocationInfo file_0 247 11 247 12.
  Definition loc_234 : location_info := LocationInfo file_0 247 11 247 12.
  Definition loc_237 : location_info := LocationInfo file_0 246 11 246 19.
  Definition loc_238 : location_info := LocationInfo file_0 246 18 246 19.
  Definition loc_239 : location_info := LocationInfo file_0 246 18 246 19.
  Definition loc_242 : location_info := LocationInfo file_0 245 16 245 29.
  Definition loc_243 : location_info := LocationInfo file_0 245 28 245 29.
  Definition loc_244 : location_info := LocationInfo file_0 245 28 245 29.
  Definition loc_249 : location_info := LocationInfo file_0 257 2 257 30.
  Definition loc_250 : location_info := LocationInfo file_0 258 2 258 22.
  Definition loc_251 : location_info := LocationInfo file_0 259 2 259 38.
  Definition loc_252 : location_info := LocationInfo file_0 260 2 260 13.
  Definition loc_253 : location_info := LocationInfo file_0 261 2 261 11.
  Definition loc_254 : location_info := LocationInfo file_0 261 9 261 10.
  Definition loc_255 : location_info := LocationInfo file_0 261 9 261 10.
  Definition loc_256 : location_info := LocationInfo file_0 260 10 260 12.
  Definition loc_257 : location_info := LocationInfo file_0 260 10 260 12.
  Definition loc_258 : location_info := LocationInfo file_0 260 11 260 12.
  Definition loc_259 : location_info := LocationInfo file_0 260 11 260 12.
  Definition loc_262 : location_info := LocationInfo file_0 259 11 259 37.
  Definition loc_263 : location_info := LocationInfo file_0 259 18 259 37.
  Definition loc_264 : location_info := LocationInfo file_0 259 18 259 31.
  Definition loc_265 : location_info := LocationInfo file_0 259 18 259 31.
  Definition loc_266 : location_info := LocationInfo file_0 259 32 259 33.
  Definition loc_267 : location_info := LocationInfo file_0 259 32 259 33.
  Definition loc_268 : location_info := LocationInfo file_0 259 35 259 36.
  Definition loc_269 : location_info := LocationInfo file_0 259 35 259 36.
  Definition loc_272 : location_info := LocationInfo file_0 258 16 258 21.
  Definition loc_273 : location_info := LocationInfo file_0 258 16 258 17.
  Definition loc_274 : location_info := LocationInfo file_0 258 16 258 17.
  Definition loc_275 : location_info := LocationInfo file_0 258 20 258 21.
  Definition loc_278 : location_info := LocationInfo file_0 257 16 257 29.
  Definition loc_279 : location_info := LocationInfo file_0 257 28 257 29.
  Definition loc_280 : location_info := LocationInfo file_0 257 28 257 29.
  Definition loc_285 : location_info := LocationInfo file_0 270 2 270 30.
  Definition loc_286 : location_info := LocationInfo file_0 271 2 271 42.
  Definition loc_287 : location_info := LocationInfo file_0 272 2 272 12.
  Definition loc_288 : location_info := LocationInfo file_0 272 9 272 11.
  Definition loc_289 : location_info := LocationInfo file_0 272 9 272 11.
  Definition loc_290 : location_info := LocationInfo file_0 272 10 272 11.
  Definition loc_291 : location_info := LocationInfo file_0 272 10 272 11.
  Definition loc_292 : location_info := LocationInfo file_0 271 11 271 41.
  Definition loc_293 : location_info := LocationInfo file_0 271 18 271 41.
  Definition loc_294 : location_info := LocationInfo file_0 271 18 271 31.
  Definition loc_295 : location_info := LocationInfo file_0 271 18 271 31.
  Definition loc_296 : location_info := LocationInfo file_0 271 32 271 37.
  Definition loc_297 : location_info := LocationInfo file_0 271 32 271 33.
  Definition loc_298 : location_info := LocationInfo file_0 271 32 271 33.
  Definition loc_299 : location_info := LocationInfo file_0 271 36 271 37.
  Definition loc_300 : location_info := LocationInfo file_0 271 39 271 40.
  Definition loc_301 : location_info := LocationInfo file_0 271 39 271 40.
  Definition loc_304 : location_info := LocationInfo file_0 270 16 270 29.
  Definition loc_305 : location_info := LocationInfo file_0 270 28 270 29.
  Definition loc_306 : location_info := LocationInfo file_0 270 28 270 29.
  Definition loc_311 : location_info := LocationInfo file_0 281 2 281 30.
  Definition loc_312 : location_info := LocationInfo file_0 282 2 282 22.
  Definition loc_313 : location_info := LocationInfo file_0 283 2 283 38.
  Definition loc_314 : location_info := LocationInfo file_0 284 2 284 12.
  Definition loc_315 : location_info := LocationInfo file_0 284 9 284 11.
  Definition loc_316 : location_info := LocationInfo file_0 284 9 284 11.
  Definition loc_317 : location_info := LocationInfo file_0 284 10 284 11.
  Definition loc_318 : location_info := LocationInfo file_0 284 10 284 11.
  Definition loc_319 : location_info := LocationInfo file_0 283 11 283 37.
  Definition loc_320 : location_info := LocationInfo file_0 283 18 283 37.
  Definition loc_321 : location_info := LocationInfo file_0 283 18 283 31.
  Definition loc_322 : location_info := LocationInfo file_0 283 18 283 31.
  Definition loc_323 : location_info := LocationInfo file_0 283 32 283 33.
  Definition loc_324 : location_info := LocationInfo file_0 283 32 283 33.
  Definition loc_325 : location_info := LocationInfo file_0 283 35 283 36.
  Definition loc_326 : location_info := LocationInfo file_0 283 35 283 36.
  Definition loc_329 : location_info := LocationInfo file_0 282 16 282 21.
  Definition loc_330 : location_info := LocationInfo file_0 282 16 282 17.
  Definition loc_331 : location_info := LocationInfo file_0 282 16 282 17.
  Definition loc_332 : location_info := LocationInfo file_0 282 20 282 21.
  Definition loc_335 : location_info := LocationInfo file_0 281 16 281 29.
  Definition loc_336 : location_info := LocationInfo file_0 281 28 281 29.
  Definition loc_337 : location_info := LocationInfo file_0 281 28 281 29.
  Definition loc_342 : location_info := LocationInfo file_0 289 2 289 11.
  Definition loc_343 : location_info := LocationInfo file_0 290 2 290 11.
  Definition loc_344 : location_info := LocationInfo file_0 291 2 291 17.
  Definition loc_345 : location_info := LocationInfo file_0 292 2 292 36.
  Definition loc_346 : location_info := LocationInfo file_0 293 2 293 12.
  Definition loc_347 : location_info := LocationInfo file_0 293 9 293 11.
  Definition loc_348 : location_info := LocationInfo file_0 293 9 293 11.
  Definition loc_349 : location_info := LocationInfo file_0 293 10 293 11.
  Definition loc_350 : location_info := LocationInfo file_0 293 10 293 11.
  Definition loc_351 : location_info := LocationInfo file_0 292 11 292 35.
  Definition loc_352 : location_info := LocationInfo file_0 292 11 292 31.
  Definition loc_353 : location_info := LocationInfo file_0 292 17 292 31.
  Definition loc_354 : location_info := LocationInfo file_0 292 29 292 30.
  Definition loc_355 : location_info := LocationInfo file_0 292 29 292 30.
  Definition loc_356 : location_info := LocationInfo file_0 292 34 292 35.
  Definition loc_359 : location_info := LocationInfo file_0 291 11 291 16.
  Definition loc_360 : location_info := LocationInfo file_0 291 11 291 12.
  Definition loc_361 : location_info := LocationInfo file_0 291 11 291 12.
  Definition loc_362 : location_info := LocationInfo file_0 291 15 291 16.
  Definition loc_365 : location_info := LocationInfo file_0 290 2 290 6.
  Definition loc_366 : location_info := LocationInfo file_0 290 2 290 6.
  Definition loc_367 : location_info := LocationInfo file_0 290 2 290 3.
  Definition loc_368 : location_info := LocationInfo file_0 290 2 290 3.
  Definition loc_369 : location_info := LocationInfo file_0 290 4 290 5.
  Definition loc_370 : location_info := LocationInfo file_0 290 9 290 10.
  Definition loc_373 : location_info := LocationInfo file_0 298 2 298 11.
  Definition loc_374 : location_info := LocationInfo file_0 299 2 299 11.
  Definition loc_375 : location_info := LocationInfo file_0 300 2 300 17.
  Definition loc_376 : location_info := LocationInfo file_0 301 2 301 34.
  Definition loc_377 : location_info := LocationInfo file_0 302 2 302 43.
  Definition loc_378 : location_info := LocationInfo file_0 303 2 303 12.
  Definition loc_379 : location_info := LocationInfo file_0 303 9 303 11.
  Definition loc_380 : location_info := LocationInfo file_0 303 9 303 11.
  Definition loc_381 : location_info := LocationInfo file_0 303 10 303 11.
  Definition loc_382 : location_info := LocationInfo file_0 303 10 303 11.
  Definition loc_383 : location_info := LocationInfo file_0 302 11 302 42.
  Definition loc_384 : location_info := LocationInfo file_0 302 11 302 38.
  Definition loc_385 : location_info := LocationInfo file_0 302 17 302 38.
  Definition loc_386 : location_info := LocationInfo file_0 302 17 302 30.
  Definition loc_387 : location_info := LocationInfo file_0 302 17 302 30.
  Definition loc_388 : location_info := LocationInfo file_0 302 31 302 33.
  Definition loc_389 : location_info := LocationInfo file_0 302 31 302 33.
  Definition loc_390 : location_info := LocationInfo file_0 302 35 302 37.
  Definition loc_391 : location_info := LocationInfo file_0 302 36 302 37.
  Definition loc_392 : location_info := LocationInfo file_0 302 41 302 42.
  Definition loc_395 : location_info := LocationInfo file_0 301 17 301 33.
  Definition loc_396 : location_info := LocationInfo file_0 301 17 301 29.
  Definition loc_397 : location_info := LocationInfo file_0 301 28 301 29.
  Definition loc_398 : location_info := LocationInfo file_0 301 28 301 29.
  Definition loc_399 : location_info := LocationInfo file_0 301 32 301 33.
  Definition loc_402 : location_info := LocationInfo file_0 300 11 300 16.
  Definition loc_403 : location_info := LocationInfo file_0 300 11 300 12.
  Definition loc_404 : location_info := LocationInfo file_0 300 11 300 12.
  Definition loc_405 : location_info := LocationInfo file_0 300 15 300 16.
  Definition loc_408 : location_info := LocationInfo file_0 299 2 299 6.
  Definition loc_409 : location_info := LocationInfo file_0 299 2 299 6.
  Definition loc_410 : location_info := LocationInfo file_0 299 2 299 3.
  Definition loc_411 : location_info := LocationInfo file_0 299 2 299 3.
  Definition loc_412 : location_info := LocationInfo file_0 299 4 299 5.
  Definition loc_413 : location_info := LocationInfo file_0 299 9 299 10.
  Definition loc_416 : location_info := LocationInfo file_0 310 2 310 30.
  Definition loc_417 : location_info := LocationInfo file_0 310 9 310 29.
  Definition loc_418 : location_info := LocationInfo file_0 310 15 310 29.

  (* Definition of struct [__cerbty_unnamed_tag_520]. *)
  Program Definition struct___cerbty_unnamed_tag_520 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [copy_alloc_id]. *)
  Definition impl_copy_alloc_id : function := {|
    f_args := [
      ("to", it_layout uintptr_t);
      ("from", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (CopyAllocId (IntOp uintptr_t) (LocInfoE loc_5 (use{IntOp uintptr_t} (LocInfoE loc_6 ("to")))) (LocInfoE loc_7 (use{PtrOp} (LocInfoE loc_8 ("from"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [int_ptr1]. *)
  Definition impl_int_ptr1 : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_15 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_16 (use{PtrOp} (LocInfoE loc_17 ("p"))))) ;
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (use{IntOp uintptr_t} (LocInfoE loc_14 ("i"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [int_ptr2]. *)
  Definition impl_int_ptr2 : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_26 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_27 (use{PtrOp} (LocInfoE loc_28 ("p"))))) ;
        locinfo: loc_23 ;
        Return (LocInfoE loc_24 (use{IntOp uintptr_t} (LocInfoE loc_25 ("i"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [int_ptr3]. *)
  Definition impl_int_ptr3 : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_39 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_40 (use{PtrOp} (LocInfoE loc_41 ("p"))))) ;
        locinfo: loc_34 ;
        Return (LocInfoE loc_35 ((LocInfoE loc_36 (use{IntOp uintptr_t} (LocInfoE loc_37 ("i")))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_38 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_38 (i2v 0 i32))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [min_ptr_val1]. *)
  Definition impl_min_ptr_val1 : function := {|
    f_args := [
      ("p1", void*);
      ("p2", void*)
    ];
    f_local_vars := [
      ("i2", it_layout uintptr_t);
      ("i1", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i1" <-{ IntOp uintptr_t }
          LocInfoE loc_67 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_68 (use{PtrOp} (LocInfoE loc_69 ("p1"))))) ;
        "i2" <-{ IntOp uintptr_t }
          LocInfoE loc_62 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("p2"))))) ;
        locinfo: loc_57 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_57 ((LocInfoE loc_58 (use{IntOp uintptr_t} (LocInfoE loc_59 ("i1")))) ≤{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_60 (use{IntOp uintptr_t} (LocInfoE loc_61 ("i2")))))
        then
        locinfo: loc_53 ;
          Goto "#2"
        else
        locinfo: loc_49 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_49 ;
        Return (LocInfoE loc_50 (use{IntOp uintptr_t} (LocInfoE loc_51 ("i2"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_53 ;
        Return (LocInfoE loc_54 (use{IntOp uintptr_t} (LocInfoE loc_55 ("i1"))))
      ]> $
      <[ "#3" :=
        locinfo: loc_49 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [min_ptr_val2]. *)
  Definition impl_min_ptr_val2 : function := {|
    f_args := [
      ("p1", void*);
      ("p2", void*)
    ];
    f_local_vars := [
      ("i2", it_layout uintptr_t);
      ("i1", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i1" <-{ IntOp uintptr_t }
          LocInfoE loc_95 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_96 (use{PtrOp} (LocInfoE loc_97 ("p1"))))) ;
        "i2" <-{ IntOp uintptr_t }
          LocInfoE loc_90 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_91 (use{PtrOp} (LocInfoE loc_92 ("p2"))))) ;
        locinfo: loc_85 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_85 ((LocInfoE loc_86 (use{IntOp uintptr_t} (LocInfoE loc_87 ("i1")))) ≤{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_88 (use{IntOp uintptr_t} (LocInfoE loc_89 ("i2")))))
        then
        locinfo: loc_81 ;
          Goto "#2"
        else
        locinfo: loc_77 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_77 ;
        Return (LocInfoE loc_78 (use{IntOp uintptr_t} (LocInfoE loc_79 ("i2"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_81 ;
        Return (LocInfoE loc_82 (use{IntOp uintptr_t} (LocInfoE loc_83 ("i1"))))
      ]> $
      <[ "#3" :=
        locinfo: loc_77 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [pointer_to_integer_comp_det]. *)
  Definition impl_pointer_to_integer_comp_det : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("x", it_layout i32);
      ("y", it_layout i32);
      ("j", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 } LocInfoE loc_161 (i2v 0 i32) ;
        "y" <-{ IntOp i32 } LocInfoE loc_158 (i2v 0 i32) ;
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_153 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_154 (&(LocInfoE loc_155 ("x"))))) ;
        "j" <-{ IntOp uintptr_t }
          LocInfoE loc_148 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_149 (&(LocInfoE loc_150 ("y"))))) ;
        locinfo: loc_143 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_143 ((LocInfoE loc_144 (use{IntOp uintptr_t} (LocInfoE loc_145 ("i")))) <{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_146 (use{IntOp uintptr_t} (LocInfoE loc_147 ("j")))))
        then
        locinfo: loc_136 ;
          Goto "#4"
        else
        locinfo: loc_140 ;
          Goto "#5"
      ]> $
      <[ "#1" :=
        locinfo: loc_130 ;
        if{IntOp i32, None}: LocInfoE loc_130 ((LocInfoE loc_131 (use{IntOp uintptr_t} (LocInfoE loc_132 ("i")))) <{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_133 (use{IntOp uintptr_t} (LocInfoE loc_134 ("j")))))
        then
        locinfo: loc_109 ;
          Goto "#2"
        else
        locinfo: loc_120 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_109 ;
        assert{IntOp i32}: (LocInfoE loc_115 ((LocInfoE loc_116 (use{IntOp i32} (LocInfoE loc_117 ("y")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_118 (i2v 10 i32)))) ;
        locinfo: loc_110 ;
        assert{IntOp i32}: (LocInfoE loc_111 ((LocInfoE loc_112 (use{IntOp i32} (LocInfoE loc_113 ("x")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_114 (i2v 0 i32)))) ;
        Return (VOID)
      ]> $
      <[ "#3" :=
        locinfo: loc_120 ;
        assert{IntOp i32}: (LocInfoE loc_126 ((LocInfoE loc_127 (use{IntOp i32} (LocInfoE loc_128 ("x")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_129 (i2v 10 i32)))) ;
        locinfo: loc_121 ;
        assert{IntOp i32}: (LocInfoE loc_122 ((LocInfoE loc_123 (use{IntOp i32} (LocInfoE loc_124 ("y")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_125 (i2v 0 i32)))) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        locinfo: loc_136 ;
        LocInfoE loc_137 ("y") <-{ IntOp i32 }
          LocInfoE loc_138 (i2v 10 i32) ;
        locinfo: loc_130 ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        locinfo: loc_140 ;
        LocInfoE loc_141 ("x") <-{ IntOp i32 }
          LocInfoE loc_142 (i2v 10 i32) ;
        locinfo: loc_130 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip1]. *)
  Definition impl_roundtrip1 : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("q", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_176 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_177 (use{PtrOp} (LocInfoE loc_178 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_171 (UnOp (CastOp $ PtrOp) (IntOp uintptr_t) (LocInfoE loc_172 (use{IntOp uintptr_t} (LocInfoE loc_173 ("i"))))) ;
        locinfo: loc_168 ;
        Return (LocInfoE loc_169 (use{PtrOp} (LocInfoE loc_170 ("q"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip2]. *)
  Definition impl_roundtrip2 : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("q", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_195 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_196 (use{PtrOp} (LocInfoE loc_197 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_188 (UnOp (CastOp $ PtrOp) (IntOp uintptr_t) (LocInfoE loc_189 ((LocInfoE loc_190 (use{IntOp uintptr_t} (LocInfoE loc_191 ("i")))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_192 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_192 (i2v 0 i32))))))) ;
        locinfo: loc_185 ;
        Return (LocInfoE loc_186 (use{PtrOp} (LocInfoE loc_187 ("q"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip3]. *)
  Definition impl_roundtrip3 (global_copy_alloc_id : loc): function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("k", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_218 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_219 (use{PtrOp} (LocInfoE loc_220 ("p"))))) ;
        "k" <-{ IntOp uintptr_t }
          LocInfoE loc_212 ((LocInfoE loc_213 (use{IntOp uintptr_t} (LocInfoE loc_214 ("i")))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_215 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_215 (i2v 0 i32))))) ;
        locinfo: loc_204 ;
        Return (LocInfoE loc_205 (Call (LocInfoE loc_207 (global_copy_alloc_id)) [@{expr} LocInfoE loc_208 (use{IntOp uintptr_t} (LocInfoE loc_209 ("k"))) ;
               LocInfoE loc_210 (use{PtrOp} (LocInfoE loc_211 ("p"))) ]))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip_and_read1]. *)
  Definition impl_roundtrip_and_read1 : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("r", it_layout i32);
      ("q", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_242 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_243 (use{PtrOp} (LocInfoE loc_244 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_237 (UnOp (CastOp $ PtrOp) (IntOp uintptr_t) (LocInfoE loc_238 (use{IntOp uintptr_t} (LocInfoE loc_239 ("i"))))) ;
        "r" <-{ IntOp i32 }
          LocInfoE loc_231 (use{IntOp i32} (LocInfoE loc_233 (!{PtrOp} (LocInfoE loc_234 ("q"))))) ;
        locinfo: loc_228 ;
        Return (LocInfoE loc_229 (use{IntOp i32} (LocInfoE loc_230 ("r"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip_and_read2]. *)
  Definition impl_roundtrip_and_read2 (global_copy_alloc_id : loc): function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("r", it_layout i32);
      ("q", void*);
      ("j", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_278 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_279 (use{PtrOp} (LocInfoE loc_280 ("p"))))) ;
        "j" <-{ IntOp uintptr_t }
          LocInfoE loc_272 ((LocInfoE loc_273 (use{IntOp uintptr_t} (LocInfoE loc_274 ("i")))) ×{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_275 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_275 (i2v 1 i32))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_262 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_263 (Call (LocInfoE loc_265 (global_copy_alloc_id)) [@{expr} LocInfoE loc_266 (use{IntOp uintptr_t} (LocInfoE loc_267 ("j"))) ;
          LocInfoE loc_268 (use{PtrOp} (LocInfoE loc_269 ("p"))) ]))) ;
        "r" <-{ IntOp i32 }
          LocInfoE loc_256 (use{IntOp i32} (LocInfoE loc_258 (!{PtrOp} (LocInfoE loc_259 ("q"))))) ;
        locinfo: loc_253 ;
        Return (LocInfoE loc_254 (use{IntOp i32} (LocInfoE loc_255 ("r"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip_and_read3]. *)
  Definition impl_roundtrip_and_read3 (global_copy_alloc_id : loc): function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("q", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_304 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_305 (use{PtrOp} (LocInfoE loc_306 ("p"))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_292 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_293 (Call (LocInfoE loc_295 (global_copy_alloc_id)) [@{expr} LocInfoE loc_296 ((LocInfoE loc_297 (use{IntOp uintptr_t} (LocInfoE loc_298 ("i")))) ×{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_299 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_299 (i2v 1 i32))))) ;
          LocInfoE loc_300 (use{PtrOp} (LocInfoE loc_301 ("p"))) ]))) ;
        locinfo: loc_287 ;
        Return (LocInfoE loc_288 (use{IntOp i32} (LocInfoE loc_290 (!{PtrOp} (LocInfoE loc_291 ("q"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip_and_read4]. *)
  Definition impl_roundtrip_and_read4 (global_copy_alloc_id : loc): function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout uintptr_t);
      ("q", void*);
      ("j", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_335 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_336 (use{PtrOp} (LocInfoE loc_337 ("p"))))) ;
        "j" <-{ IntOp uintptr_t }
          LocInfoE loc_329 ((LocInfoE loc_330 (use{IntOp uintptr_t} (LocInfoE loc_331 ("i")))) ×{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_332 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_332 (i2v 1 i32))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_319 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_320 (Call (LocInfoE loc_322 (global_copy_alloc_id)) [@{expr} LocInfoE loc_323 (use{IntOp uintptr_t} (LocInfoE loc_324 ("j"))) ;
          LocInfoE loc_325 (use{PtrOp} (LocInfoE loc_326 ("p"))) ]))) ;
        locinfo: loc_314 ;
        Return (LocInfoE loc_315 (use{IntOp i32} (LocInfoE loc_317 (!{PtrOp} (LocInfoE loc_318 ("q"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip_and_read_past_the_end]. *)
  Definition impl_roundtrip_and_read_past_the_end : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("x", mk_array_layout (it_layout i32) 1);
      ("q", void*);
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_343 ;
        LocInfoE loc_366 ((LocInfoE loc_368 ("x")) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_369 (i2v 0 i32))) <-{ IntOp i32 }
          LocInfoE loc_370 (i2v 0 i32) ;
        "p" <-{ PtrOp }
          LocInfoE loc_359 ((LocInfoE loc_360 (&(LocInfoE loc_361 ("x")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_362 (i2v 1 i32))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_351 ((LocInfoE loc_352 (UnOp (CastOp $ PtrOp) (IntOp uintptr_t) (LocInfoE loc_353 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_354 (use{PtrOp} (LocInfoE loc_355 ("p")))))))) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_356 (i2v 1 i32))) ;
        locinfo: loc_346 ;
        Return (LocInfoE loc_347 (use{IntOp i32} (LocInfoE loc_349 (!{PtrOp} (LocInfoE loc_350 ("q"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [roundtrip_and_read_past_the_end_copy_alloc_id]. *)
  Definition impl_roundtrip_and_read_past_the_end_copy_alloc_id (global_copy_alloc_id : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("x", mk_array_layout (it_layout i32) 1);
      ("q", void*);
      ("p", void*);
      ("pi", it_layout uintptr_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_374 ;
        LocInfoE loc_409 ((LocInfoE loc_411 ("x")) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_412 (i2v 0 i32))) <-{ IntOp i32 }
          LocInfoE loc_413 (i2v 0 i32) ;
        "p" <-{ PtrOp }
          LocInfoE loc_402 ((LocInfoE loc_403 (&(LocInfoE loc_404 ("x")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_405 (i2v 1 i32))) ;
        "pi" <-{ IntOp uintptr_t }
          LocInfoE loc_395 ((LocInfoE loc_396 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_397 (use{PtrOp} (LocInfoE loc_398 ("p")))))) +{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_399 (UnOp (CastOp $ IntOp uintptr_t) (IntOp i32) (LocInfoE loc_399 (i2v 0 i32))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_383 ((LocInfoE loc_384 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_385 (Call (LocInfoE loc_387 (global_copy_alloc_id)) [@{expr} LocInfoE loc_388 (use{IntOp uintptr_t} (LocInfoE loc_389 ("pi"))) ;
          LocInfoE loc_390 (&(LocInfoE loc_391 ("x"))) ])))) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_392 (i2v 1 i32))) ;
        locinfo: loc_378 ;
        Return (LocInfoE loc_379 (use{IntOp i32} (LocInfoE loc_381 (!{PtrOp} (LocInfoE loc_382 ("q"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [cast_NULL]. *)
  Definition impl_cast_NULL : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_416 ;
        Return (LocInfoE loc_417 (UnOp (CastOp $ IntOp i32) (PtrOp) (LocInfoE loc_418 (NULL))))
      ]> $∅
    )%E
  |}.
End code.
