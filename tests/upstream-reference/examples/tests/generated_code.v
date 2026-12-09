From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/tests.c]. *)
Section code.
  Definition file_0 : string := "include/assume.h".
  Definition file_1 : string := "examples/tests.c".
  Definition file_2 : string := "include/refinedc.h".
  Definition loc_2 : location_info := LocationInfo file_2 117 2 117 47.
  Definition loc_3 : location_info := LocationInfo file_2 117 9 117 46.
  Definition loc_4 : location_info := LocationInfo file_2 117 9 117 32.
  Definition loc_5 : location_info := LocationInfo file_2 117 33 117 37.
  Definition loc_6 : location_info := LocationInfo file_2 117 33 117 37.
  Definition loc_7 : location_info := LocationInfo file_2 117 39 117 45.
  Definition loc_8 : location_info := LocationInfo file_2 117 39 117 45.
  Definition loc_11 : location_info := LocationInfo file_0 138 2 138 12.
  Definition loc_12 : location_info := LocationInfo file_0 143 2 143 11.
  Definition loc_13 : location_info := LocationInfo file_0 143 9 143 10.
  Definition loc_14 : location_info := LocationInfo file_0 138 10 138 12.
  Definition loc_15 : location_info := LocationInfo file_0 138 8 138 9.
  Definition loc_18 : location_info := LocationInfo file_1 152 2 152 19.
  Definition loc_19 : location_info := LocationInfo file_1 153 2 153 13.
  Definition loc_20 : location_info := LocationInfo file_1 154 2 154 12.
  Definition loc_21 : location_info := LocationInfo file_1 155 2 155 14.
  Definition loc_22 : location_info := LocationInfo file_1 156 2 156 13.
  Definition loc_23 : location_info := LocationInfo file_1 158 2 158 21.
  Definition loc_24 : location_info := LocationInfo file_1 159 2 159 21.
  Definition loc_25 : location_info := LocationInfo file_1 160 2 160 21.
  Definition loc_26 : location_info := LocationInfo file_1 161 2 161 21.
  Definition loc_27 : location_info := LocationInfo file_1 162 2 162 21.
  Definition loc_28 : location_info := LocationInfo file_1 164 2 164 17.
  Definition loc_29 : location_info := LocationInfo file_1 165 2 165 16.
  Definition loc_30 : location_info := LocationInfo file_1 166 2 166 16.
  Definition loc_31 : location_info := LocationInfo file_1 167 2 167 16.
  Definition loc_32 : location_info := LocationInfo file_1 168 2 168 16.
  Definition loc_33 : location_info := LocationInfo file_1 170 2 170 9.
  Definition loc_35 : location_info := LocationInfo file_1 168 9 168 16.
  Definition loc_37 : location_info := LocationInfo file_1 168 2 168 16.
  Definition loc_38 : location_info := LocationInfo file_1 168 5 168 7.
  Definition loc_40 : location_info := LocationInfo file_1 168 6 168 7.
  Definition loc_41 : location_info := LocationInfo file_1 168 6 168 7.
  Definition loc_42 : location_info := LocationInfo file_1 167 9 167 16.
  Definition loc_44 : location_info := LocationInfo file_1 167 2 167 16.
  Definition loc_45 : location_info := LocationInfo file_1 167 5 167 7.
  Definition loc_47 : location_info := LocationInfo file_1 167 6 167 7.
  Definition loc_48 : location_info := LocationInfo file_1 167 6 167 7.
  Definition loc_49 : location_info := LocationInfo file_1 166 9 166 16.
  Definition loc_51 : location_info := LocationInfo file_1 166 2 166 16.
  Definition loc_52 : location_info := LocationInfo file_1 166 5 166 7.
  Definition loc_54 : location_info := LocationInfo file_1 166 6 166 7.
  Definition loc_55 : location_info := LocationInfo file_1 166 6 166 7.
  Definition loc_56 : location_info := LocationInfo file_1 165 9 165 16.
  Definition loc_58 : location_info := LocationInfo file_1 165 2 165 16.
  Definition loc_59 : location_info := LocationInfo file_1 165 5 165 7.
  Definition loc_61 : location_info := LocationInfo file_1 165 6 165 7.
  Definition loc_62 : location_info := LocationInfo file_1 165 6 165 7.
  Definition loc_63 : location_info := LocationInfo file_1 164 10 164 17.
  Definition loc_65 : location_info := LocationInfo file_1 164 2 164 17.
  Definition loc_66 : location_info := LocationInfo file_1 164 5 164 8.
  Definition loc_68 : location_info := LocationInfo file_1 164 6 164 8.
  Definition loc_69 : location_info := LocationInfo file_1 164 6 164 8.
  Definition loc_70 : location_info := LocationInfo file_1 162 14 162 21.
  Definition loc_72 : location_info := LocationInfo file_1 162 2 162 21.
  Definition loc_73 : location_info := LocationInfo file_1 162 5 162 12.
  Definition loc_74 : location_info := LocationInfo file_1 162 5 162 7.
  Definition loc_75 : location_info := LocationInfo file_1 162 5 162 7.
  Definition loc_76 : location_info := LocationInfo file_1 162 11 162 12.
  Definition loc_77 : location_info := LocationInfo file_1 162 11 162 12.
  Definition loc_78 : location_info := LocationInfo file_1 161 14 161 21.
  Definition loc_80 : location_info := LocationInfo file_1 161 2 161 21.
  Definition loc_81 : location_info := LocationInfo file_1 161 5 161 12.
  Definition loc_82 : location_info := LocationInfo file_1 161 5 161 7.
  Definition loc_83 : location_info := LocationInfo file_1 161 5 161 7.
  Definition loc_84 : location_info := LocationInfo file_1 161 11 161 12.
  Definition loc_85 : location_info := LocationInfo file_1 161 11 161 12.
  Definition loc_86 : location_info := LocationInfo file_1 160 14 160 21.
  Definition loc_88 : location_info := LocationInfo file_1 160 2 160 21.
  Definition loc_89 : location_info := LocationInfo file_1 160 5 160 12.
  Definition loc_90 : location_info := LocationInfo file_1 160 5 160 7.
  Definition loc_91 : location_info := LocationInfo file_1 160 5 160 7.
  Definition loc_92 : location_info := LocationInfo file_1 160 11 160 12.
  Definition loc_93 : location_info := LocationInfo file_1 160 11 160 12.
  Definition loc_94 : location_info := LocationInfo file_1 159 14 159 21.
  Definition loc_96 : location_info := LocationInfo file_1 159 2 159 21.
  Definition loc_97 : location_info := LocationInfo file_1 159 5 159 12.
  Definition loc_98 : location_info := LocationInfo file_1 159 5 159 7.
  Definition loc_99 : location_info := LocationInfo file_1 159 5 159 7.
  Definition loc_100 : location_info := LocationInfo file_1 159 11 159 12.
  Definition loc_101 : location_info := LocationInfo file_1 159 11 159 12.
  Definition loc_102 : location_info := LocationInfo file_1 158 14 158 21.
  Definition loc_104 : location_info := LocationInfo file_1 158 2 158 21.
  Definition loc_105 : location_info := LocationInfo file_1 158 5 158 12.
  Definition loc_106 : location_info := LocationInfo file_1 158 5 158 7.
  Definition loc_107 : location_info := LocationInfo file_1 158 5 158 7.
  Definition loc_108 : location_info := LocationInfo file_1 158 11 158 12.
  Definition loc_109 : location_info := LocationInfo file_1 158 11 158 12.
  Definition loc_110 : location_info := LocationInfo file_1 156 11 156 12.
  Definition loc_113 : location_info := LocationInfo file_1 155 12 155 13.
  Definition loc_116 : location_info := LocationInfo file_1 154 10 154 11.
  Definition loc_119 : location_info := LocationInfo file_1 153 11 153 12.
  Definition loc_122 : location_info := LocationInfo file_1 152 17 152 18.
  Definition loc_127 : location_info := LocationInfo file_1 175 2 175 11.
  Definition loc_128 : location_info := LocationInfo file_1 175 9 175 10.
  Definition loc_131 : location_info := LocationInfo file_1 183 2 183 16.
  Definition loc_132 : location_info := LocationInfo file_1 184 2 184 27.
  Definition loc_133 : location_info := LocationInfo file_1 185 2 185 92.
  Definition loc_134 : location_info := LocationInfo file_1 185 9 185 90.
  Definition loc_135 : location_info := LocationInfo file_1 185 9 185 85.
  Definition loc_136 : location_info := LocationInfo file_1 185 10 185 34.
  Definition loc_137 : location_info := LocationInfo file_1 185 10 185 16.
  Definition loc_138 : location_info := LocationInfo file_1 185 11 185 16.
  Definition loc_139 : location_info := LocationInfo file_1 185 20 185 34.
  Definition loc_140 : location_info := LocationInfo file_1 185 37 185 80.
  Definition loc_141 : location_info := LocationInfo file_1 185 37 185 76.
  Definition loc_142 : location_info := LocationInfo file_1 185 38 185 47.
  Definition loc_143 : location_info := LocationInfo file_1 185 38 185 45.
  Definition loc_144 : location_info := LocationInfo file_1 185 38 185 45.
  Definition loc_145 : location_info := LocationInfo file_1 185 50 185 59.
  Definition loc_146 : location_info := LocationInfo file_1 185 50 185 57.
  Definition loc_147 : location_info := LocationInfo file_1 185 50 185 57.
  Definition loc_148 : location_info := LocationInfo file_1 185 62 185 75.
  Definition loc_149 : location_info := LocationInfo file_1 185 62 185 73.
  Definition loc_150 : location_info := LocationInfo file_1 185 62 185 73.
  Definition loc_151 : location_info := LocationInfo file_1 185 79 185 80.
  Definition loc_152 : location_info := LocationInfo file_1 185 83 185 84.
  Definition loc_153 : location_info := LocationInfo file_1 185 89 185 90.
  Definition loc_154 : location_info := LocationInfo file_1 184 9 184 25.
  Definition loc_155 : location_info := LocationInfo file_1 184 9 184 20.
  Definition loc_156 : location_info := LocationInfo file_1 184 10 184 11.
  Definition loc_157 : location_info := LocationInfo file_1 184 14 184 15.
  Definition loc_158 : location_info := LocationInfo file_1 184 18 184 19.
  Definition loc_159 : location_info := LocationInfo file_1 184 24 184 25.
  Definition loc_160 : location_info := LocationInfo file_1 183 14 183 15.
  Definition loc_165 : location_info := LocationInfo file_1 190 2 190 30.
  Definition loc_166 : location_info := LocationInfo file_1 191 2 191 17.
  Definition loc_167 : location_info := LocationInfo file_1 191 9 191 15.
  Definition loc_168 : location_info := LocationInfo file_1 191 9 191 10.
  Definition loc_169 : location_info := LocationInfo file_1 191 14 191 15.
  Definition loc_170 : location_info := LocationInfo file_1 190 2 190 29.
  Definition loc_171 : location_info := LocationInfo file_1 190 3 190 7.
  Definition loc_173 : location_info := LocationInfo file_1 190 5 190 6.
  Definition loc_174 : location_info := LocationInfo file_1 190 10 190 24.
  Definition loc_175 : location_info := LocationInfo file_1 190 10 190 21.
  Definition loc_176 : location_info := LocationInfo file_1 190 10 190 19.
  Definition loc_177 : location_info := LocationInfo file_1 190 10 190 19.
  Definition loc_178 : location_info := LocationInfo file_1 190 23 190 24.
  Definition loc_179 : location_info := LocationInfo file_1 190 27 190 28.
  Definition loc_182 : location_info := LocationInfo file_1 197 2 197 29.
  Definition loc_183 : location_info := LocationInfo file_1 198 2 198 30.
  Definition loc_184 : location_info := LocationInfo file_1 199 2 199 39.
  Definition loc_185 : location_info := LocationInfo file_1 200 2 200 41.
  Definition loc_186 : location_info := LocationInfo file_1 201 2 201 41.
  Definition loc_187 : location_info := LocationInfo file_1 202 2 202 37.
  Definition loc_188 : location_info := LocationInfo file_1 203 2 203 33.
  Definition loc_189 : location_info := LocationInfo file_1 204 2 204 38.
  Definition loc_190 : location_info := LocationInfo file_1 207 2 207 21.
  Definition loc_191 : location_info := LocationInfo file_1 208 2 208 19.
  Definition loc_192 : location_info := LocationInfo file_1 208 9 208 17.
  Definition loc_193 : location_info := LocationInfo file_1 208 9 208 11.
  Definition loc_194 : location_info := LocationInfo file_1 208 10 208 11.
  Definition loc_195 : location_info := LocationInfo file_1 208 15 208 17.
  Definition loc_196 : location_info := LocationInfo file_1 208 16 208 17.
  Definition loc_197 : location_info := LocationInfo file_1 207 9 207 19.
  Definition loc_198 : location_info := LocationInfo file_1 207 9 207 14.
  Definition loc_199 : location_info := LocationInfo file_1 207 10 207 14.
  Definition loc_200 : location_info := LocationInfo file_1 207 12 207 13.
  Definition loc_201 : location_info := LocationInfo file_1 207 18 207 19.
  Definition loc_202 : location_info := LocationInfo file_1 204 9 204 36.
  Definition loc_203 : location_info := LocationInfo file_1 204 9 204 22.
  Definition loc_204 : location_info := LocationInfo file_1 204 9 204 22.
  Definition loc_205 : location_info := LocationInfo file_1 204 26 204 36.
  Definition loc_206 : location_info := LocationInfo file_1 203 9 203 31.
  Definition loc_207 : location_info := LocationInfo file_1 203 9 203 23.
  Definition loc_208 : location_info := LocationInfo file_1 203 9 203 23.
  Definition loc_209 : location_info := LocationInfo file_1 203 27 203 31.
  Definition loc_210 : location_info := LocationInfo file_1 202 9 202 35.
  Definition loc_211 : location_info := LocationInfo file_1 202 9 202 21.
  Definition loc_212 : location_info := LocationInfo file_1 202 9 202 21.
  Definition loc_213 : location_info := LocationInfo file_1 202 25 202 35.
  Definition loc_214 : location_info := LocationInfo file_1 201 31 201 40.
  Definition loc_215 : location_info := LocationInfo file_1 201 31 201 32.
  Definition loc_216 : location_info := LocationInfo file_1 201 31 201 32.
  Definition loc_217 : location_info := LocationInfo file_1 201 35 201 40.
  Definition loc_218 : location_info := LocationInfo file_1 201 36 201 40.
  Definition loc_219 : location_info := LocationInfo file_1 201 36 201 40.
  Definition loc_222 : location_info := LocationInfo file_1 200 32 200 40.
  Definition loc_223 : location_info := LocationInfo file_1 200 32 200 33.
  Definition loc_224 : location_info := LocationInfo file_1 200 32 200 33.
  Definition loc_225 : location_info := LocationInfo file_1 200 36 200 40.
  Definition loc_226 : location_info := LocationInfo file_1 200 36 200 40.
  Definition loc_229 : location_info := LocationInfo file_1 199 30 199 38.
  Definition loc_230 : location_info := LocationInfo file_1 199 30 199 31.
  Definition loc_231 : location_info := LocationInfo file_1 199 30 199 31.
  Definition loc_232 : location_info := LocationInfo file_1 199 34 199 38.
  Definition loc_233 : location_info := LocationInfo file_1 199 34 199 38.
  Definition loc_236 : location_info := LocationInfo file_1 198 19 198 29.
  Definition loc_239 : location_info := LocationInfo file_1 197 22 197 28.
  Definition loc_244 : location_info := LocationInfo file_1 213 2 213 31.
  Definition loc_245 : location_info := LocationInfo file_1 215 2 215 22.
  Definition loc_246 : location_info := LocationInfo file_1 215 9 215 21.
  Definition loc_247 : location_info := LocationInfo file_1 215 9 215 14.
  Definition loc_248 : location_info := LocationInfo file_1 215 9 215 10.
  Definition loc_249 : location_info := LocationInfo file_1 215 9 215 10.
  Definition loc_250 : location_info := LocationInfo file_1 215 13 215 14.
  Definition loc_251 : location_info := LocationInfo file_1 215 13 215 14.
  Definition loc_252 : location_info := LocationInfo file_1 215 16 215 21.
  Definition loc_253 : location_info := LocationInfo file_1 215 16 215 17.
  Definition loc_254 : location_info := LocationInfo file_1 215 16 215 17.
  Definition loc_255 : location_info := LocationInfo file_1 215 20 215 21.
  Definition loc_256 : location_info := LocationInfo file_1 215 20 215 21.
  Definition loc_257 : location_info := LocationInfo file_1 213 10 213 30.
  Definition loc_258 : location_info := LocationInfo file_1 213 11 213 25.
  Definition loc_259 : location_info := LocationInfo file_1 213 27 213 29.
  Definition loc_264 : location_info := LocationInfo file_1 223 2 223 16.
  Definition loc_265 : location_info := LocationInfo file_1 223 9 223 15.
  Definition loc_266 : location_info := LocationInfo file_1 223 9 223 15.
  Definition loc_269 : location_info := LocationInfo file_1 229 2 229 26.
  Definition loc_270 : location_info := LocationInfo file_1 229 9 229 25.
  Definition loc_271 : location_info := LocationInfo file_1 229 9 229 23.
  Definition loc_272 : location_info := LocationInfo file_1 229 9 229 23.
  Definition loc_275 : location_info := LocationInfo file_1 234 2 238 3.
  Definition loc_276 : location_info := LocationInfo file_1 239 2 239 41.
  Definition loc_277 : location_info := LocationInfo file_1 240 2 240 58.
  Definition loc_278 : location_info := LocationInfo file_1 241 2 241 29.
  Definition loc_279 : location_info := LocationInfo file_1 241 9 241 27.
  Definition loc_280 : location_info := LocationInfo file_1 240 24 240 38.
  Definition loc_281 : location_info := LocationInfo file_1 240 26 240 36.
  Definition loc_282 : location_info := LocationInfo file_1 240 33 240 34.
  Definition loc_283 : location_info := LocationInfo file_1 240 44 240 58.
  Definition loc_284 : location_info := LocationInfo file_1 240 46 240 56.
  Definition loc_285 : location_info := LocationInfo file_1 240 53 240 54.
  Definition loc_286 : location_info := LocationInfo file_1 240 5 240 22.
  Definition loc_287 : location_info := LocationInfo file_1 239 9 239 39.
  Definition loc_288 : location_info := LocationInfo file_1 239 9 239 22.
  Definition loc_289 : location_info := LocationInfo file_1 239 9 239 17.
  Definition loc_290 : location_info := LocationInfo file_1 239 10 239 11.
  Definition loc_291 : location_info := LocationInfo file_1 239 15 239 16.
  Definition loc_292 : location_info := LocationInfo file_1 239 21 239 22.
  Definition loc_293 : location_info := LocationInfo file_1 239 26 239 39.
  Definition loc_294 : location_info := LocationInfo file_1 239 26 239 34.
  Definition loc_295 : location_info := LocationInfo file_1 239 27 239 28.
  Definition loc_296 : location_info := LocationInfo file_1 239 32 239 33.
  Definition loc_297 : location_info := LocationInfo file_1 239 38 239 39.
  Definition loc_298 : location_info := LocationInfo file_1 234 23 236 3.
  Definition loc_299 : location_info := LocationInfo file_1 235 4 235 14.
  Definition loc_300 : location_info := LocationInfo file_1 235 11 235 12.
  Definition loc_301 : location_info := LocationInfo file_1 236 9 238 3.
  Definition loc_302 : location_info := LocationInfo file_1 237 4 237 14.
  Definition loc_303 : location_info := LocationInfo file_1 237 11 237 12.
  Definition loc_304 : location_info := LocationInfo file_1 234 6 234 21.
  Definition loc_305 : location_info := LocationInfo file_1 234 6 234 14.
  Definition loc_306 : location_info := LocationInfo file_1 234 7 234 8.
  Definition loc_307 : location_info := LocationInfo file_1 234 12 234 13.
  Definition loc_308 : location_info := LocationInfo file_1 234 18 234 21.
  Definition loc_309 : location_info := LocationInfo file_1 234 18 234 19.
  Definition loc_310 : location_info := LocationInfo file_1 234 20 234 21.
  Definition loc_313 : location_info := LocationInfo file_1 246 2 246 8.
  Definition loc_314 : location_info := LocationInfo file_1 247 2 247 15.
  Definition loc_315 : location_info := LocationInfo file_1 249 2 251 3.
  Definition loc_316 : location_info := LocationInfo file_1 253 2 257 3.
  Definition loc_317 : location_info := LocationInfo file_1 259 2 259 13.
  Definition loc_318 : location_info := LocationInfo file_1 261 2 261 27.
  Definition loc_319 : location_info := LocationInfo file_1 262 2 264 3.
  Definition loc_320 : location_info := LocationInfo file_1 266 2 270 3.
  Definition loc_321 : location_info := LocationInfo file_1 272 2 272 13.
  Definition loc_322 : location_info := LocationInfo file_1 272 9 272 11.
  Definition loc_324 : location_info := LocationInfo file_1 272 10 272 11.
  Definition loc_325 : location_info := LocationInfo file_1 272 10 272 11.
  Definition loc_326 : location_info := LocationInfo file_1 266 8 268 3.
  Definition loc_327 : location_info := LocationInfo file_1 267 4 267 14.
  Definition loc_328 : location_info := LocationInfo file_1 267 11 267 12.
  Definition loc_329 : location_info := LocationInfo file_1 268 9 270 3.
  Definition loc_330 : location_info := LocationInfo file_1 269 4 269 14.
  Definition loc_331 : location_info := LocationInfo file_1 269 11 269 12.
  Definition loc_332 : location_info := LocationInfo file_1 266 5 266 7.
  Definition loc_334 : location_info := LocationInfo file_1 266 6 266 7.
  Definition loc_335 : location_info := LocationInfo file_1 266 6 266 7.
  Definition loc_336 : location_info := LocationInfo file_1 262 7 264 3.
  Definition loc_337 : location_info := LocationInfo file_1 263 4 263 14.
  Definition loc_338 : location_info := LocationInfo file_1 263 11 263 12.
  Definition loc_339 : location_info := LocationInfo file_1 262 2 264 3.
  Definition loc_340 : location_info := LocationInfo file_1 262 5 262 6.
  Definition loc_341 : location_info := LocationInfo file_1 262 5 262 6.
  Definition loc_342 : location_info := LocationInfo file_1 261 12 261 26.
  Definition loc_345 : location_info := LocationInfo file_1 259 9 259 11.
  Definition loc_346 : location_info := LocationInfo file_1 259 9 259 11.
  Definition loc_347 : location_info := LocationInfo file_1 253 8 255 3.
  Definition loc_348 : location_info := LocationInfo file_1 254 4 254 14.
  Definition loc_349 : location_info := LocationInfo file_1 254 11 254 12.
  Definition loc_350 : location_info := LocationInfo file_1 255 9 257 3.
  Definition loc_351 : location_info := LocationInfo file_1 256 4 256 14.
  Definition loc_352 : location_info := LocationInfo file_1 256 11 256 12.
  Definition loc_353 : location_info := LocationInfo file_1 253 5 253 7.
  Definition loc_354 : location_info := LocationInfo file_1 253 5 253 7.
  Definition loc_355 : location_info := LocationInfo file_1 249 9 251 3.
  Definition loc_356 : location_info := LocationInfo file_1 250 4 250 14.
  Definition loc_357 : location_info := LocationInfo file_1 250 11 250 12.
  Definition loc_358 : location_info := LocationInfo file_1 249 2 251 3.
  Definition loc_359 : location_info := LocationInfo file_1 249 5 249 8.
  Definition loc_361 : location_info := LocationInfo file_1 249 6 249 8.
  Definition loc_362 : location_info := LocationInfo file_1 249 6 249 8.
  Definition loc_363 : location_info := LocationInfo file_1 247 12 247 14.
  Definition loc_364 : location_info := LocationInfo file_1 247 13 247 14.
  Definition loc_371 : location_info := LocationInfo file_1 286 2 286 19.
  Definition loc_372 : location_info := LocationInfo file_1 287 2 287 13.
  Definition loc_373 : location_info := LocationInfo file_1 288 2 288 14.
  Definition loc_374 : location_info := LocationInfo file_1 288 9 288 13.
  Definition loc_375 : location_info := LocationInfo file_1 288 9 288 13.
  Definition loc_376 : location_info := LocationInfo file_1 287 2 287 8.
  Definition loc_377 : location_info := LocationInfo file_1 287 2 287 6.
  Definition loc_378 : location_info := LocationInfo file_1 287 11 287 12.
  Definition loc_381 : location_info := LocationInfo file_1 322 4 322 13.
  Definition loc_382 : location_info := LocationInfo file_1 322 11 322 12.
  Definition loc_383 : location_info := LocationInfo file_1 322 11 322 12.
  Definition loc_386 : location_info := LocationInfo file_1 336 2 336 13.
  Definition loc_387 : location_info := LocationInfo file_1 336 9 336 12.
  Definition loc_388 : location_info := LocationInfo file_1 336 9 336 12.
  Definition loc_389 : location_info := LocationInfo file_1 336 9 336 10.
  Definition loc_392 : location_info := LocationInfo file_1 341 2 341 88.
  Definition loc_393 : location_info := LocationInfo file_1 341 9 341 87.
  Definition loc_394 : location_info := LocationInfo file_1 341 66 341 86.
  Definition loc_395 : location_info := LocationInfo file_1 341 67 341 78.
  Definition loc_396 : location_info := LocationInfo file_1 341 68 341 69.
  Definition loc_397 : location_info := LocationInfo file_1 341 72 341 77.
  Definition loc_398 : location_info := LocationInfo file_1 341 81 341 85.
  Definition loc_401 : location_info := LocationInfo file_1 347 2 347 66.
  Definition loc_402 : location_info := LocationInfo file_1 348 2 348 12.
  Definition loc_403 : location_info := LocationInfo file_1 348 9 348 11.
  Definition loc_404 : location_info := LocationInfo file_1 348 9 348 11.
  Definition loc_405 : location_info := LocationInfo file_1 347 22 347 65.
  Definition loc_406 : location_info := LocationInfo file_1 347 22 347 23.
  Definition loc_407 : location_info := LocationInfo file_1 347 26 347 44.
  Definition loc_408 : location_info := LocationInfo file_1 347 43 347 44.
  Definition loc_409 : location_info := LocationInfo file_1 347 47 347 65.
  Definition loc_410 : location_info := LocationInfo file_1 347 64 347 65.
  Definition loc_415 : location_info := LocationInfo file_1 357 2 367 17.
  Definition loc_416 : location_info := LocationInfo file_1 367 17 371 12.
  Definition loc_417 : location_info := LocationInfo file_1 374 2 385 17.
  Definition loc_418 : location_info := LocationInfo file_1 385 17 389 12.
  Definition loc_419 : location_info := LocationInfo file_1 390 2 390 11.
  Definition loc_420 : location_info := LocationInfo file_1 390 9 390 10.
  Definition loc_421 : location_info := LocationInfo file_1 390 9 390 10.
  Definition loc_422 : location_info := LocationInfo file_1 385 15 385 16.
  Definition loc_423 : location_info := LocationInfo file_1 367 15 367 16.
  Definition loc_428 : location_info := LocationInfo file_1 399 2 399 12.
  Definition loc_429 : location_info := LocationInfo file_1 401 2 410 17.
  Definition loc_430 : location_info := LocationInfo file_1 410 17 414 12.
  Definition loc_431 : location_info := LocationInfo file_1 415 2 415 28.
  Definition loc_432 : location_info := LocationInfo file_1 417 2 428 17.
  Definition loc_433 : location_info := LocationInfo file_1 428 17 432 12.
  Definition loc_434 : location_info := LocationInfo file_1 433 2 433 28.
  Definition loc_435 : location_info := LocationInfo file_1 433 2 433 23.
  Definition loc_436 : location_info := LocationInfo file_1 433 2 433 23.
  Definition loc_437 : location_info := LocationInfo file_1 433 24 433 26.
  Definition loc_438 : location_info := LocationInfo file_1 428 15 428 16.
  Definition loc_439 : location_info := LocationInfo file_1 415 2 415 23.
  Definition loc_440 : location_info := LocationInfo file_1 415 2 415 23.
  Definition loc_441 : location_info := LocationInfo file_1 415 24 415 26.
  Definition loc_442 : location_info := LocationInfo file_1 410 15 410 16.
  Definition loc_443 : location_info := LocationInfo file_1 399 10 399 11.
  Definition loc_448 : location_info := LocationInfo file_1 441 2 441 9.
  Definition loc_452 : location_info := LocationInfo file_1 447 2 447 13.
  Definition loc_453 : location_info := LocationInfo file_1 449 2 458 19.
  Definition loc_454 : location_info := LocationInfo file_1 458 19 462 14.
  Definition loc_455 : location_info := LocationInfo file_1 463 2 463 19.
  Definition loc_456 : location_info := LocationInfo file_1 464 2 464 9.
  Definition loc_458 : location_info := LocationInfo file_1 463 2 463 14.
  Definition loc_459 : location_info := LocationInfo file_1 463 2 463 14.
  Definition loc_460 : location_info := LocationInfo file_1 463 15 463 17.
  Definition loc_461 : location_info := LocationInfo file_1 463 16 463 17.
  Definition loc_462 : location_info := LocationInfo file_1 458 17 458 18.
  Definition loc_463 : location_info := LocationInfo file_1 447 10 447 12.
  Definition loc_468 : location_info := LocationInfo file_1 475 2 475 13.
  Definition loc_469 : location_info := LocationInfo file_1 475 14 475 25.
  Definition loc_470 : location_info := LocationInfo file_1 476 2 476 14.
  Definition loc_471 : location_info := LocationInfo file_1 476 2 476 3.
  Definition loc_472 : location_info := LocationInfo file_1 476 2 476 3.
  Definition loc_473 : location_info := LocationInfo file_1 476 2 476 3.
  Definition loc_474 : location_info := LocationInfo file_1 476 4 476 7.
  Definition loc_475 : location_info := LocationInfo file_1 476 5 476 7.
  Definition loc_476 : location_info := LocationInfo file_1 476 9 476 12.
  Definition loc_477 : location_info := LocationInfo file_1 476 10 476 12.
  Definition loc_478 : location_info := LocationInfo file_1 475 23 475 24.
  Definition loc_481 : location_info := LocationInfo file_1 475 11 475 12.
  Definition loc_486 : location_info := LocationInfo file_1 483 2 483 9.
  Definition loc_487 : location_info := LocationInfo file_1 484 2 484 11.
  Definition loc_488 : location_info := LocationInfo file_1 484 9 484 10.
  Definition loc_489 : location_info := LocationInfo file_1 484 9 484 10.
  Definition loc_490 : location_info := LocationInfo file_1 483 2 483 4.
  Definition loc_491 : location_info := LocationInfo file_1 483 3 483 4.
  Definition loc_492 : location_info := LocationInfo file_1 483 3 483 4.
  Definition loc_493 : location_info := LocationInfo file_1 483 7 483 8.
  Definition loc_496 : location_info := LocationInfo file_1 489 2 489 19.
  Definition loc_497 : location_info := LocationInfo file_1 489 2 489 10.
  Definition loc_498 : location_info := LocationInfo file_1 489 2 489 10.
  Definition loc_499 : location_info := LocationInfo file_1 489 11 489 17.
  Definition loc_502 : location_info := LocationInfo file_1 501 2 686 3.
  Definition loc_503 : location_info := LocationInfo file_1 501 13 686 3.
  Definition loc_504 : location_info := LocationInfo file_1 501 14 513 36.
  Definition loc_506 : location_info := LocationInfo file_1 513 4 513 36.
  Definition loc_507 : location_info := LocationInfo file_1 513 36 517 15.
  Definition loc_508 : location_info := LocationInfo file_1 517 15 522 13.
  Definition loc_510 : location_info := LocationInfo file_1 522 4 522 13.
  Definition loc_511 : location_info := LocationInfo file_1 531 4 531 36.
  Definition loc_512 : location_info := LocationInfo file_1 531 36 535 15.
  Definition loc_513 : location_info := LocationInfo file_1 535 15 539 13.
  Definition loc_515 : location_info := LocationInfo file_1 539 4 539 13.
  Definition loc_516 : location_info := LocationInfo file_1 548 4 548 36.
  Definition loc_517 : location_info := LocationInfo file_1 548 36 552 15.
  Definition loc_518 : location_info := LocationInfo file_1 552 15 558 18.
  Definition loc_520 : location_info := LocationInfo file_1 558 4 558 18.
  Definition loc_521 : location_info := LocationInfo file_1 567 4 567 36.
  Definition loc_522 : location_info := LocationInfo file_1 567 36 571 15.
  Definition loc_523 : location_info := LocationInfo file_1 571 15 575 18.
  Definition loc_525 : location_info := LocationInfo file_1 575 4 575 18.
  Definition loc_526 : location_info := LocationInfo file_1 584 4 584 36.
  Definition loc_527 : location_info := LocationInfo file_1 584 36 588 15.
  Definition loc_528 : location_info := LocationInfo file_1 588 15 595 32.
  Definition loc_530 : location_info := LocationInfo file_1 595 4 595 32.
  Definition loc_531 : location_info := LocationInfo file_1 604 4 604 36.
  Definition loc_532 : location_info := LocationInfo file_1 604 36 608 15.
  Definition loc_533 : location_info := LocationInfo file_1 608 15 615 32.
  Definition loc_535 : location_info := LocationInfo file_1 615 4 615 32.
  Definition loc_536 : location_info := LocationInfo file_1 624 4 624 36.
  Definition loc_537 : location_info := LocationInfo file_1 624 36 628 15.
  Definition loc_538 : location_info := LocationInfo file_1 628 15 635 32.
  Definition loc_540 : location_info := LocationInfo file_1 635 4 635 32.
  Definition loc_541 : location_info := LocationInfo file_1 644 4 644 36.
  Definition loc_542 : location_info := LocationInfo file_1 644 36 648 15.
  Definition loc_543 : location_info := LocationInfo file_1 648 15 655 32.
  Definition loc_545 : location_info := LocationInfo file_1 655 4 655 32.
  Definition loc_546 : location_info := LocationInfo file_1 664 4 664 36.
  Definition loc_547 : location_info := LocationInfo file_1 664 36 668 15.
  Definition loc_548 : location_info := LocationInfo file_1 668 15 681 36.
  Definition loc_550 : location_info := LocationInfo file_1 681 4 681 36.
  Definition loc_551 : location_info := LocationInfo file_1 681 36 685 15.
  Definition loc_552 : location_info := LocationInfo file_1 681 31 681 35.
  Definition loc_553 : location_info := LocationInfo file_1 681 32 681 35.
  Definition loc_554 : location_info := LocationInfo file_1 664 31 664 35.
  Definition loc_555 : location_info := LocationInfo file_1 664 32 664 35.
  Definition loc_556 : location_info := LocationInfo file_1 655 30 655 32.
  Definition loc_557 : location_info := LocationInfo file_1 655 4 655 32.
  Definition loc_558 : location_info := LocationInfo file_1 655 8 655 28.
  Definition loc_559 : location_info := LocationInfo file_1 655 8 655 10.
  Definition loc_560 : location_info := LocationInfo file_1 655 8 655 10.
  Definition loc_561 : location_info := LocationInfo file_1 655 14 655 28.
  Definition loc_562 : location_info := LocationInfo file_1 644 31 644 35.
  Definition loc_563 : location_info := LocationInfo file_1 644 32 644 35.
  Definition loc_564 : location_info := LocationInfo file_1 635 30 635 32.
  Definition loc_565 : location_info := LocationInfo file_1 635 4 635 32.
  Definition loc_566 : location_info := LocationInfo file_1 635 8 635 28.
  Definition loc_567 : location_info := LocationInfo file_1 635 8 635 10.
  Definition loc_568 : location_info := LocationInfo file_1 635 8 635 10.
  Definition loc_569 : location_info := LocationInfo file_1 635 14 635 28.
  Definition loc_570 : location_info := LocationInfo file_1 624 31 624 35.
  Definition loc_571 : location_info := LocationInfo file_1 624 32 624 35.
  Definition loc_572 : location_info := LocationInfo file_1 615 30 615 32.
  Definition loc_573 : location_info := LocationInfo file_1 615 4 615 32.
  Definition loc_574 : location_info := LocationInfo file_1 615 8 615 28.
  Definition loc_575 : location_info := LocationInfo file_1 615 8 615 10.
  Definition loc_576 : location_info := LocationInfo file_1 615 8 615 10.
  Definition loc_577 : location_info := LocationInfo file_1 615 14 615 28.
  Definition loc_578 : location_info := LocationInfo file_1 604 31 604 35.
  Definition loc_579 : location_info := LocationInfo file_1 604 32 604 35.
  Definition loc_580 : location_info := LocationInfo file_1 595 30 595 32.
  Definition loc_581 : location_info := LocationInfo file_1 595 4 595 32.
  Definition loc_582 : location_info := LocationInfo file_1 595 8 595 28.
  Definition loc_583 : location_info := LocationInfo file_1 595 8 595 10.
  Definition loc_584 : location_info := LocationInfo file_1 595 8 595 10.
  Definition loc_585 : location_info := LocationInfo file_1 595 14 595 28.
  Definition loc_586 : location_info := LocationInfo file_1 584 31 584 35.
  Definition loc_587 : location_info := LocationInfo file_1 584 32 584 35.
  Definition loc_588 : location_info := LocationInfo file_1 575 16 575 18.
  Definition loc_589 : location_info := LocationInfo file_1 575 4 575 18.
  Definition loc_590 : location_info := LocationInfo file_1 575 8 575 14.
  Definition loc_591 : location_info := LocationInfo file_1 575 8 575 9.
  Definition loc_592 : location_info := LocationInfo file_1 575 8 575 9.
  Definition loc_593 : location_info := LocationInfo file_1 575 13 575 14.
  Definition loc_594 : location_info := LocationInfo file_1 567 31 567 35.
  Definition loc_595 : location_info := LocationInfo file_1 567 32 567 35.
  Definition loc_596 : location_info := LocationInfo file_1 558 16 558 18.
  Definition loc_597 : location_info := LocationInfo file_1 558 4 558 18.
  Definition loc_598 : location_info := LocationInfo file_1 558 8 558 14.
  Definition loc_599 : location_info := LocationInfo file_1 558 8 558 9.
  Definition loc_600 : location_info := LocationInfo file_1 558 13 558 14.
  Definition loc_601 : location_info := LocationInfo file_1 548 31 548 35.
  Definition loc_602 : location_info := LocationInfo file_1 548 32 548 35.
  Definition loc_603 : location_info := LocationInfo file_1 539 11 539 13.
  Definition loc_604 : location_info := LocationInfo file_1 539 4 539 13.
  Definition loc_605 : location_info := LocationInfo file_1 539 8 539 9.
  Definition loc_606 : location_info := LocationInfo file_1 539 8 539 9.
  Definition loc_607 : location_info := LocationInfo file_1 531 31 531 35.
  Definition loc_608 : location_info := LocationInfo file_1 531 32 531 35.
  Definition loc_609 : location_info := LocationInfo file_1 522 11 522 13.
  Definition loc_610 : location_info := LocationInfo file_1 522 4 522 13.
  Definition loc_611 : location_info := LocationInfo file_1 522 8 522 9.
  Definition loc_612 : location_info := LocationInfo file_1 513 31 513 35.
  Definition loc_613 : location_info := LocationInfo file_1 513 32 513 35.
  Definition loc_614 : location_info := LocationInfo file_1 501 10 501 11.
  Definition loc_615 : location_info := LocationInfo file_1 501 10 501 11.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [test]. *)
  Program Definition struct_test := {|
    sl_members := [
      (Some "a", it_layout i32)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [node]. *)
  Program Definition struct_node := {|
    sl_members := [
      (Some "key", it_layout i32);
      (None, Layout 4%nat 0%nat);
      (Some "a", mk_array_layout void* 2)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [test2]. *)
  Program Definition struct_test2 := {|
    sl_members := [
      (Some "a", it_layout i32);
      (None, Layout 4%nat 0%nat);
      (Some "next", void*)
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

  (* Definition of function [safe_exit]. *)
  Definition impl_safe_exit : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_15 ;
        if{IntOp i32, None}: LocInfoE loc_15 (i2v 1 i32)
        then
        locinfo: loc_11 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (i2v 0 i32))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test1]. *)
  Definition impl_test1 : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("c", it_layout u8);
      ("s", it_layout i16);
      ("ll", it_layout i64);
      ("l", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "ll" <-{ IntOp i64 }
          LocInfoE loc_122 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_122 (i2v 0 i32))) ;
        "l" <-{ IntOp i64 }
          LocInfoE loc_119 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_119 (i2v 0 i32))) ;
        "i" <-{ IntOp i32 } LocInfoE loc_116 (i2v 0 i32) ;
        "s" <-{ IntOp i16 }
          LocInfoE loc_113 (UnOp (CastOp $ IntOp i16) (IntOp i32) (LocInfoE loc_113 (i2v 0 i32))) ;
        "c" <-{ IntOp u8 }
          LocInfoE loc_110 (UnOp (CastOp $ IntOp u8) (IntOp i32) (LocInfoE loc_110 (i2v 0 i32))) ;
        locinfo: loc_105 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_105 ((LocInfoE loc_106 (use{IntOp i64} (LocInfoE loc_107 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_108 (use{IntOp i64} (LocInfoE loc_109 ("l")))))
        then
        locinfo: loc_102 ;
          Goto "#29"
        else
        locinfo: loc_97 ;
          Goto "#30"
      ]> $
      <[ "#1" :=
        locinfo: loc_97 ;
        if{IntOp i32, Some "#2"}: LocInfoE loc_97 ((LocInfoE loc_98 (use{IntOp i64} (LocInfoE loc_99 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_100 (use{IntOp i64} (LocInfoE loc_101 ("l")))))
        then
        locinfo: loc_94 ;
          Goto "#27"
        else
        locinfo: loc_89 ;
          Goto "#28"
      ]> $
      <[ "#10" :=
        locinfo: loc_33 ;
        Return (VOID)
      ]> $
      <[ "#11" :=
        locinfo: loc_35 ;
        Return (VOID)
      ]> $
      <[ "#12" :=
        locinfo: loc_33 ;
        Goto "#10"
      ]> $
      <[ "#13" :=
        locinfo: loc_42 ;
        Return (VOID)
      ]> $
      <[ "#14" :=
        locinfo: loc_38 ;
        Goto "#9"
      ]> $
      <[ "#15" :=
        locinfo: loc_49 ;
        Return (VOID)
      ]> $
      <[ "#16" :=
        locinfo: loc_45 ;
        Goto "#8"
      ]> $
      <[ "#17" :=
        locinfo: loc_56 ;
        Return (VOID)
      ]> $
      <[ "#18" :=
        locinfo: loc_52 ;
        Goto "#7"
      ]> $
      <[ "#19" :=
        locinfo: loc_63 ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_89 ;
        if{IntOp i32, Some "#3"}: LocInfoE loc_89 ((LocInfoE loc_90 (use{IntOp i64} (LocInfoE loc_91 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_92 (UnOp (CastOp $ IntOp i64) (IntOp i32) (LocInfoE loc_92 (use{IntOp i32} (LocInfoE loc_93 ("i")))))))
        then
        locinfo: loc_86 ;
          Goto "#25"
        else
        locinfo: loc_81 ;
          Goto "#26"
      ]> $
      <[ "#20" :=
        locinfo: loc_59 ;
        Goto "#6"
      ]> $
      <[ "#21" :=
        locinfo: loc_70 ;
        Return (VOID)
      ]> $
      <[ "#22" :=
        locinfo: loc_66 ;
        Goto "#5"
      ]> $
      <[ "#23" :=
        locinfo: loc_78 ;
        Return (VOID)
      ]> $
      <[ "#24" :=
        locinfo: loc_73 ;
        Goto "#4"
      ]> $
      <[ "#25" :=
        locinfo: loc_86 ;
        Return (VOID)
      ]> $
      <[ "#26" :=
        locinfo: loc_81 ;
        Goto "#3"
      ]> $
      <[ "#27" :=
        locinfo: loc_94 ;
        Return (VOID)
      ]> $
      <[ "#28" :=
        locinfo: loc_89 ;
        Goto "#2"
      ]> $
      <[ "#29" :=
        locinfo: loc_102 ;
        Return (VOID)
      ]> $
      <[ "#3" :=
        locinfo: loc_81 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp i64} (LocInfoE loc_83 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_84 (UnOp (CastOp $ IntOp i64) (IntOp i16) (LocInfoE loc_84 (use{IntOp i16} (LocInfoE loc_85 ("s")))))))
        then
        locinfo: loc_78 ;
          Goto "#23"
        else
        locinfo: loc_73 ;
          Goto "#24"
      ]> $
      <[ "#30" :=
        locinfo: loc_97 ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        locinfo: loc_73 ;
        if{IntOp i32, Some "#5"}: LocInfoE loc_73 ((LocInfoE loc_74 (use{IntOp i64} (LocInfoE loc_75 ("ll")))) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_76 (UnOp (CastOp $ IntOp i64) (IntOp u8) (LocInfoE loc_76 (use{IntOp u8} (LocInfoE loc_77 ("c")))))))
        then
        locinfo: loc_70 ;
          Goto "#21"
        else
        locinfo: loc_66 ;
          Goto "#22"
      ]> $
      <[ "#5" :=
        locinfo: loc_66 ;
        if{IntOp i32, Some "#6"}: LocInfoE loc_66 ((UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_68 (use{IntOp i64} (LocInfoE loc_69 ("ll")))))
        then
        locinfo: loc_63 ;
          Goto "#19"
        else
        locinfo: loc_59 ;
          Goto "#20"
      ]> $
      <[ "#6" :=
        locinfo: loc_59 ;
        if{IntOp i32, Some "#7"}: LocInfoE loc_59 ((UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)) ={IntOp i64, IntOp i64, i32} (LocInfoE loc_61 (use{IntOp i64} (LocInfoE loc_62 ("l")))))
        then
        locinfo: loc_56 ;
          Goto "#17"
        else
        locinfo: loc_52 ;
          Goto "#18"
      ]> $
      <[ "#7" :=
        locinfo: loc_52 ;
        if{IntOp i32, Some "#8"}: LocInfoE loc_52 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_54 (use{IntOp i32} (LocInfoE loc_55 ("i")))))
        then
        locinfo: loc_49 ;
          Goto "#15"
        else
        locinfo: loc_45 ;
          Goto "#16"
      ]> $
      <[ "#8" :=
        locinfo: loc_45 ;
        if{IntOp i32, Some "#9"}: LocInfoE loc_45 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_47 (UnOp (CastOp $ IntOp i32) (IntOp i16) (LocInfoE loc_47 (use{IntOp i16} (LocInfoE loc_48 ("s")))))))
        then
        locinfo: loc_42 ;
          Goto "#13"
        else
        locinfo: loc_38 ;
          Goto "#14"
      ]> $
      <[ "#9" :=
        locinfo: loc_38 ;
        if{IntOp i32, Some "#10"}: LocInfoE loc_38 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_40 (UnOp (CastOp $ IntOp i32) (IntOp u8) (LocInfoE loc_40 (use{IntOp u8} (LocInfoE loc_41 ("c")))))))
        then
        locinfo: loc_35 ;
          Goto "#11"
        else
        locinfo: loc_33 ;
          Goto "#12"
      ]> $∅
    )%E
  |}.

  (* Definition of function [return1]. *)
  Definition impl_return1 : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_127 ;
        Return (LocInfoE loc_128 (i2v 1 i32))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_ternary]. *)
  Definition impl_test_ternary (global_return1 global_unreachable : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("local", it_layout i32)
    ];
    f_init := "#0";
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
        (LocInfoE loc_142 (Call (LocInfoE loc_144 (global_return1)) [@{expr}  ]))
        (LocInfoE loc_145 (Call (LocInfoE loc_147 (global_return1)) [@{expr}  ]))
        (LocInfoE loc_148 (Call (LocInfoE loc_150 (global_unreachable)) [@{expr}  ])))) +{IntOp i32, IntOp i32} (LocInfoE loc_151 (i2v 3 i32))))
        (LocInfoE loc_152 (i2v 2 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_153 (i2v 4 i32)))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_assume]. *)
  Definition impl_test_assume (global_safe_exit : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_165 ;
        expr: (LocInfoE loc_170 (IfE
        (IntOp i32)
        (LocInfoE loc_171 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_173 (i2v 0 i32))))
        (LocInfoE loc_174 ((LocInfoE loc_175 (Call (LocInfoE loc_177 (global_safe_exit)) [@{expr}  ])) ,{IntOp i32, IntOp i32} (LocInfoE loc_178 (i2v 0 i32))))
        (LocInfoE loc_179 (i2v 0 i32)))) ;
        locinfo: loc_166 ;
        assert{IntOp i32}: (LocInfoE loc_167 ((LocInfoE loc_168 (i2v 1 i32)) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_169 (i2v 2 i32)))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_bits]. *)
  Definition impl_test_bits : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("selecting_bits", it_layout u32);
      ("mask", it_layout u32);
      ("clearing_bits", it_layout u32);
      ("setting_bits", it_layout u32);
      ("a", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "mask" <-{ IntOp u32 }
          LocInfoE loc_239 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_239 (i2v 240 i32))) ;
        "a" <-{ IntOp u32 }
          LocInfoE loc_236 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_236 (i2v 305419896 i32))) ;
        "setting_bits" <-{ IntOp u32 }
          LocInfoE loc_229 ((LocInfoE loc_230 (use{IntOp u32} (LocInfoE loc_231 ("a")))) |{IntOp u32, IntOp u32} (LocInfoE loc_232 (use{IntOp u32} (LocInfoE loc_233 ("mask"))))) ;
        "selecting_bits" <-{ IntOp u32 }
          LocInfoE loc_222 ((LocInfoE loc_223 (use{IntOp u32} (LocInfoE loc_224 ("a")))) &{IntOp u32, IntOp u32} (LocInfoE loc_225 (use{IntOp u32} (LocInfoE loc_226 ("mask"))))) ;
        "clearing_bits" <-{ IntOp u32 }
          LocInfoE loc_214 ((LocInfoE loc_215 (use{IntOp u32} (LocInfoE loc_216 ("a")))) &{IntOp u32, IntOp u32} (LocInfoE loc_217 (UnOp NotIntOp (IntOp u32) (LocInfoE loc_218 (use{IntOp u32} (LocInfoE loc_219 ("mask"))))))) ;
        locinfo: loc_187 ;
        assert{IntOp i32}: (LocInfoE loc_210 ((LocInfoE loc_211 (use{IntOp u32} (LocInfoE loc_212 ("setting_bits")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_213 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_213 (i2v 305420024 i32)))))) ;
        locinfo: loc_188 ;
        assert{IntOp i32}: (LocInfoE loc_206 ((LocInfoE loc_207 (use{IntOp u32} (LocInfoE loc_208 ("selecting_bits")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_209 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_209 (i2v 112 i32)))))) ;
        locinfo: loc_189 ;
        assert{IntOp i32}: (LocInfoE loc_202 ((LocInfoE loc_203 (use{IntOp u32} (LocInfoE loc_204 ("clearing_bits")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_205 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_205 (i2v 305419784 i32)))))) ;
        locinfo: loc_190 ;
        assert{IntOp i32}: (LocInfoE loc_197 ((LocInfoE loc_198 (UnOp NotIntOp (IntOp i32) (LocInfoE loc_199 (UnOp NegOp (IntOp i32) (LocInfoE loc_200 (i2v 2 i32)))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_201 (i2v 1 i32)))) ;
        locinfo: loc_191 ;
        assert{IntOp i32}: (LocInfoE loc_192 ((LocInfoE loc_193 (UnOp NotIntOp (IntOp i32) (LocInfoE loc_194 (i2v 0 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_195 (UnOp NegOp (IntOp i32) (LocInfoE loc_196 (i2v 1 i32)))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_comma]. *)
  Definition impl_test_comma : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("x", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 }
          LocInfoE loc_257 ((LocInfoE loc_258 (NULL)) ,{PtrOp, IntOp i32} (LocInfoE loc_259 (i2v 42 i32))) ;
        locinfo: loc_245 ;
        Return (LocInfoE loc_246 ((LocInfoE loc_247 ((LocInfoE loc_248 (use{IntOp i32} (LocInfoE loc_249 ("x")))) +{IntOp i32, IntOp i32} (LocInfoE loc_250 (use{IntOp i32} (LocInfoE loc_251 ("x")))))) ,{IntOp i32, IntOp i32} (LocInfoE loc_252 ((LocInfoE loc_253 (use{IntOp i32} (LocInfoE loc_254 ("x")))) -{IntOp i32, IntOp i32} (LocInfoE loc_255 (use{IntOp i32} (LocInfoE loc_256 ("x"))))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [inline_global1]. *)
  Definition impl_inline_global1 (global_global : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_264 ;
        Return (LocInfoE loc_265 (use{IntOp i32} (LocInfoE loc_266 (global_global))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [inline_global2]. *)
  Definition impl_inline_global2 (global_inline_global1 : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_269 ;
        Return (LocInfoE loc_270 (Call (LocInfoE loc_272 (global_inline_global1)) [@{expr}  ]))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_logical]. *)
  Definition impl_test_logical : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_304 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_304 ((LocInfoE loc_305 ((LocInfoE loc_306 (i2v 1 i32)) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_307 (i2v 2 i32)))) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_308 ((LocInfoE loc_309 (i2v 0 i32)) /{IntOp i32, IntOp i32} (LocInfoE loc_310 (i2v 0 i32)))))
        then
        locinfo: loc_299 ;
          Goto "#5"
        else
        locinfo: loc_302 ;
          Goto "#6"
      ]> $
      <[ "#1" :=
        locinfo: loc_276 ;
        assert{IntOp i32}: (LocInfoE loc_287 ((LocInfoE loc_288 ((LocInfoE loc_289 ((LocInfoE loc_290 (i2v 1 i32)) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_291 (i2v 2 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_292 (i2v 1 i32)))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_293 ((LocInfoE loc_294 ((LocInfoE loc_295 (i2v 2 i32)) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_296 (i2v 0 i32)))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_297 (i2v 1 i32)))))) ;
        locinfo: loc_286 ;
        if{IntOp i32, Some "#2"}: LocInfoE loc_286 (i2v (max_int i32) i32)
        then
        locinfo: loc_281 ;
          Goto "#3"
        else
        locinfo: loc_284 ;
          Goto "#4"
      ]> $
      <[ "#2" :=
        locinfo: loc_278 ;
        assert{IntOp u32}: (LocInfoE loc_279 (i2v (max_int u32) u32)) ;
        Return (VOID)
      ]> $
      <[ "#3" :=
        locinfo: loc_281 ;
        assert{IntOp i32}: (LocInfoE loc_282 (i2v 1 i32)) ;
        locinfo: loc_278 ;
        Goto "#2"
      ]> $
      <[ "#4" :=
        locinfo: loc_284 ;
        assert{IntOp i32}: (LocInfoE loc_285 (i2v 0 i32)) ;
        locinfo: loc_278 ;
        Goto "#2"
      ]> $
      <[ "#5" :=
        locinfo: loc_299 ;
        assert{IntOp i32}: (LocInfoE loc_300 (i2v 1 i32)) ;
        locinfo: loc_276 ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        locinfo: loc_302 ;
        assert{IntOp i32}: (LocInfoE loc_303 (i2v 0 i32)) ;
        locinfo: loc_276 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_not_ptr]. *)
  Definition impl_test_not_ptr : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("p", void*);
      ("pi", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "pi" <-{ PtrOp } LocInfoE loc_363 (&(LocInfoE loc_364 ("i"))) ;
        locinfo: loc_359 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_359 ((UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_361 (use{PtrOp} (LocInfoE loc_362 ("pi")))))
        then
        locinfo: loc_356 ;
          Goto "#11"
        else
        locinfo: loc_353 ;
          Goto "#12"
      ]> $
      <[ "#1" :=
        locinfo: loc_353 ;
        if{PtrOp, Some "#2"}: LocInfoE loc_353 (use{PtrOp} (LocInfoE loc_354 ("pi")))
        then
        locinfo: loc_348 ;
          Goto "#9"
        else
        locinfo: loc_351 ;
          Goto "#10"
      ]> $
      <[ "#10" :=
        locinfo: loc_351 ;
        assert{IntOp i32}: (LocInfoE loc_352 (i2v 0 i32)) ;
        locinfo: loc_317 ;
        Goto "#2"
      ]> $
      <[ "#11" :=
        locinfo: loc_356 ;
        assert{IntOp i32}: (LocInfoE loc_357 (i2v 0 i32)) ;
        locinfo: loc_353 ;
        Goto "#1"
      ]> $
      <[ "#12" :=
        locinfo: loc_353 ;
        Goto "#1"
      ]> $
      <[ "#2" :=
        locinfo: loc_317 ;
        assert{PtrOp}: (LocInfoE loc_345 (use{PtrOp} (LocInfoE loc_346 ("pi")))) ;
        "p" <-{ PtrOp } LocInfoE loc_342 (NULL) ;
        locinfo: loc_340 ;
        if{PtrOp, Some "#3"}: LocInfoE loc_340 (use{PtrOp} (LocInfoE loc_341 ("p")))
        then
        locinfo: loc_337 ;
          Goto "#7"
        else
        locinfo: loc_332 ;
          Goto "#8"
      ]> $
      <[ "#3" :=
        locinfo: loc_332 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_332 ((UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_334 (use{PtrOp} (LocInfoE loc_335 ("p")))))
        then
        locinfo: loc_327 ;
          Goto "#5"
        else
        locinfo: loc_330 ;
          Goto "#6"
      ]> $
      <[ "#4" :=
        locinfo: loc_321 ;
        assert{IntOp i32}: (LocInfoE loc_322 ((UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)) ={PtrOp, PtrOp, i32} (LocInfoE loc_324 (use{PtrOp} (LocInfoE loc_325 ("p")))))) ;
        Return (VOID)
      ]> $
      <[ "#5" :=
        locinfo: loc_327 ;
        assert{IntOp i32}: (LocInfoE loc_328 (i2v 1 i32)) ;
        locinfo: loc_321 ;
        Goto "#4"
      ]> $
      <[ "#6" :=
        locinfo: loc_330 ;
        assert{IntOp i32}: (LocInfoE loc_331 (i2v 0 i32)) ;
        locinfo: loc_321 ;
        Goto "#4"
      ]> $
      <[ "#7" :=
        locinfo: loc_337 ;
        assert{IntOp i32}: (LocInfoE loc_338 (i2v 0 i32)) ;
        locinfo: loc_332 ;
        Goto "#3"
      ]> $
      <[ "#8" :=
        locinfo: loc_332 ;
        Goto "#3"
      ]> $
      <[ "#9" :=
        locinfo: loc_348 ;
        assert{IntOp i32}: (LocInfoE loc_349 (i2v 1 i32)) ;
        locinfo: loc_317 ;
        Goto "#2"
      ]> $∅
    )%E
  |}.

  (* Definition of function [main]. *)
  Definition impl_main : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Return (i2v 0 i32)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_struct_return]. *)
  Definition impl_test_struct_return : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("test", layout_of struct_test)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_372 ;
        LocInfoE loc_376 ((LocInfoE loc_377 ("test")) at{struct_test} "a") <-{ IntOp i32 }
          LocInfoE loc_378 (i2v 1 i32) ;
        locinfo: loc_373 ;
        Return (LocInfoE loc_374 (use{StructOp struct_test ([ IntOp i32 ])} (LocInfoE loc_375 ("test"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_fn_params]. *)
  Definition impl_test_fn_params : function := {|
    f_args := [
      ("f", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_381 ;
        Return (LocInfoE loc_382 (use{PtrOp} (LocInfoE loc_383 ("f"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_struct2]. *)
  Definition impl_test_struct2 : function := {|
    f_args := [
      ("s", layout_of struct_test2)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_386 ;
        Return (LocInfoE loc_387 (use{IntOp i32} (LocInfoE loc_388 ((LocInfoE loc_389 ("s")) at{struct_test2} "a"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_reduce]. *)
  Definition impl_test_reduce : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_392 ;
        Return (LocInfoE loc_393 (AnnotExpr 1%nat ReduceAnnot (LocInfoE loc_394 ((LocInfoE loc_395 ((LocInfoE loc_396 (i2v 1 i32)) |{IntOp i32, IntOp i32} (LocInfoE loc_397 (i2v 4080 i32)))) &{IntOp i32, IntOp i32} (LocInfoE loc_398 (i2v 255 i32))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_conditional_annot]. *)
  Definition impl_test_conditional_annot : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("i2", it_layout u16)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i2" <-{ IntOp u16 }
          LocInfoE loc_405 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_405 (IfE
          (IntOp i32) (LocInfoE loc_406 (i2v 0 i32))
          (LocInfoE loc_407 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_407 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_408 (i2v 0 i32))))))
          (LocInfoE loc_409 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_409 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_410 (i2v 0 i32))))))))) ;
        locinfo: loc_402 ;
        Return (LocInfoE loc_403 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_403 (use{IntOp u16} (LocInfoE loc_404 ("i2"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_rc_assert]. *)
  Definition impl_test_rc_assert : function := {|
    f_args := [
      ("i", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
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
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_manual_exist_arg]. *)
  Definition impl_test_manual_exist_arg : function := {|
    f_args := [
      ("i", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_manual_exist_arg_client]. *)
  Definition impl_test_manual_exist_arg_client (global_test_manual_exist_arg : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("x", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 } LocInfoE loc_443 (i2v 8 i32) ;
        locinfo: loc_429 ;
        annot: (AssertAnnot "1") ;
        expr: (LocInfoE loc_442 (i2v 0 i32)) ;
        locinfo: loc_431 ;
        expr: (LocInfoE loc_431 (Call (LocInfoE loc_440 (global_test_manual_exist_arg)) [@{expr} LocInfoE loc_441 (i2v 20 i32) ])) ;
        locinfo: loc_432 ;
        annot: (AssertAnnot "0") ;
        expr: (LocInfoE loc_438 (i2v 0 i32)) ;
        locinfo: loc_434 ;
        expr: (LocInfoE loc_434 (Call (LocInfoE loc_436 (global_test_manual_exist_arg)) [@{expr} LocInfoE loc_437 (i2v 40 i32) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [context_noop]. *)
  Definition impl_context_noop : function := {|
    f_args := [
      ("a", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_448 ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [context_caller]. *)
  Definition impl_context_caller (global_context_noop : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("n", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "n" <-{ IntOp i32 } LocInfoE loc_463 (i2v 42 i32) ;
        locinfo: loc_453 ;
        annot: (AssertAnnot "0") ;
        expr: (LocInfoE loc_462 (i2v 0 i32)) ;
        locinfo: loc_455 ;
        expr: (LocInfoE loc_455 (Call (LocInfoE loc_459 (global_context_noop)) [@{expr} LocInfoE loc_460 (&(LocInfoE loc_461 ("n"))) ])) ;
        locinfo: loc_456 ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_hof]. *)
  Definition impl_test_hof : function := {|
    f_args := [
      ("f", void*)
    ];
    f_local_vars := [
      ("n1", it_layout i32);
      ("n2", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "n1" <-{ IntOp i32 } LocInfoE loc_481 (i2v 0 i32) ;
        "n2" <-{ IntOp i32 } LocInfoE loc_478 (i2v 0 i32) ;
        locinfo: loc_470 ;
        expr: (LocInfoE loc_470 (Call (LocInfoE loc_472 (use{PtrOp} (LocInfoE loc_473 ("f")))) [@{expr} LocInfoE loc_474 (&(LocInfoE loc_475 ("n1"))) ;
        LocInfoE loc_476 (&(LocInfoE loc_477 ("n2"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_f]. *)
  Definition impl_test_f : function := {|
    f_args := [
      ("x", void*);
      ("y", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_486 ;
        LocInfoE loc_491 (!{PtrOp} (LocInfoE loc_492 ("x"))) <-{ IntOp i32 }
          LocInfoE loc_493 (i2v 1 i32) ;
        locinfo: loc_487 ;
        Return (LocInfoE loc_488 (use{PtrOp} (LocInfoE loc_489 ("x"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_hof_client]. *)
  Definition impl_test_hof_client (global_test_f global_test_hof : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_496 ;
        expr: (LocInfoE loc_496 (Call (LocInfoE loc_498 (global_test_hof)) [@{expr} LocInfoE loc_499 (global_test_f) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_case_printing]. *)
  Definition impl_test_case_printing : function := {|
    f_args := [
      ("n", it_layout i32);
      ("m", it_layout i32);
      ("p1", void*);
      ("p2", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_502 ;
        Switch i32
          (LocInfoE loc_614 (use{IntOp i32} (LocInfoE loc_615 ("n"))))
          (
            <[ 1 := 0%nat ]> $
            <[ 2 := 1%nat ]> $
            <[ 3 := 2%nat ]> $
            <[ 4 := 3%nat ]> $
            <[ 5 := 4%nat ]> $
            <[ 6 := 5%nat ]> $
            <[ 7 := 6%nat ]> $
            <[ 8 := 7%nat ]> $
            <[ 9 := 8%nat ]> ∅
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
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        locinfo: loc_521 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_594 (&(LocInfoE loc_595 ("n")))) ;
        locinfo: loc_523 ;
        Goto "#7"
      ]> $
      <[ "#11" :=
        locinfo: loc_574 ;
        if{IntOp i32, Some "#16"}: LocInfoE loc_574 ((LocInfoE loc_575 (use{PtrOp} (LocInfoE loc_576 ("p1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_577 (NULL)))
        then
        locinfo: loc_536 ;
          Goto "#26"
        else
        locinfo: loc_536 ;
          Goto "#27"
      ]> $
      <[ "#12" :=
        locinfo: loc_526 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_586 (&(LocInfoE loc_587 ("n")))) ;
        locinfo: loc_528 ;
        Goto "#9"
      ]> $
      <[ "#13" :=
        locinfo: loc_566 ;
        if{IntOp i32, Some "#18"}: LocInfoE loc_566 ((LocInfoE loc_567 (use{PtrOp} (LocInfoE loc_568 ("p2")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_569 (NULL)))
        then
        locinfo: loc_541 ;
          Goto "#24"
        else
        locinfo: loc_541 ;
          Goto "#25"
      ]> $
      <[ "#14" :=
        locinfo: loc_531 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_578 (&(LocInfoE loc_579 ("n")))) ;
        locinfo: loc_533 ;
        Goto "#11"
      ]> $
      <[ "#15" :=
        locinfo: loc_558 ;
        if{IntOp i32, Some "#20"}: LocInfoE loc_558 ((LocInfoE loc_559 (use{PtrOp} (LocInfoE loc_560 ("p2")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_561 (NULL)))
        then
        locinfo: loc_546 ;
          Goto "#22"
        else
        locinfo: loc_546 ;
          Goto "#23"
      ]> $
      <[ "#16" :=
        locinfo: loc_536 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_570 (&(LocInfoE loc_571 ("n")))) ;
        locinfo: loc_538 ;
        Goto "#13"
      ]> $
      <[ "#17" :=
        locinfo: loc_550 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_552 (&(LocInfoE loc_553 ("n")))) ;
        Goto "#1"
      ]> $
      <[ "#18" :=
        locinfo: loc_541 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_562 (&(LocInfoE loc_563 ("n")))) ;
        locinfo: loc_543 ;
        Goto "#15"
      ]> $
      <[ "#19" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        locinfo: loc_506 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_612 (&(LocInfoE loc_613 ("n")))) ;
        locinfo: loc_508 ;
        Goto "#3"
      ]> $
      <[ "#20" :=
        locinfo: loc_546 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_554 (&(LocInfoE loc_555 ("n")))) ;
        locinfo: loc_548 ;
        Goto "#17"
      ]> $
      <[ "#22" :=
        locinfo: loc_546 ;
        Goto "#20"
      ]> $
      <[ "#23" :=
        locinfo: loc_546 ;
        Goto "#20"
      ]> $
      <[ "#24" :=
        locinfo: loc_541 ;
        Goto "#18"
      ]> $
      <[ "#25" :=
        locinfo: loc_541 ;
        Goto "#18"
      ]> $
      <[ "#26" :=
        locinfo: loc_536 ;
        Goto "#16"
      ]> $
      <[ "#27" :=
        locinfo: loc_536 ;
        Goto "#16"
      ]> $
      <[ "#28" :=
        locinfo: loc_531 ;
        Goto "#14"
      ]> $
      <[ "#29" :=
        locinfo: loc_531 ;
        Goto "#14"
      ]> $
      <[ "#3" :=
        locinfo: loc_611 ;
        if{IntOp i32, Some "#6"}: LocInfoE loc_611 (i2v 1 i32)
        then
        locinfo: loc_511 ;
          Goto "#36"
        else
        locinfo: loc_511 ;
          Goto "#37"
      ]> $
      <[ "#30" :=
        locinfo: loc_526 ;
        Goto "#12"
      ]> $
      <[ "#31" :=
        locinfo: loc_526 ;
        Goto "#12"
      ]> $
      <[ "#32" :=
        locinfo: loc_521 ;
        Goto "#10"
      ]> $
      <[ "#33" :=
        locinfo: loc_521 ;
        Goto "#10"
      ]> $
      <[ "#34" :=
        locinfo: loc_516 ;
        Goto "#8"
      ]> $
      <[ "#35" :=
        locinfo: loc_516 ;
        Goto "#8"
      ]> $
      <[ "#36" :=
        locinfo: loc_511 ;
        Goto "#6"
      ]> $
      <[ "#37" :=
        locinfo: loc_511 ;
        Goto "#6"
      ]> $
      <[ "#4" :=
        locinfo: loc_605 ;
        if{IntOp i32, Some "#8"}: LocInfoE loc_605 (use{IntOp i32} (LocInfoE loc_606 ("m")))
        then
        locinfo: loc_516 ;
          Goto "#34"
        else
        locinfo: loc_516 ;
          Goto "#35"
      ]> $
      <[ "#5" :=
        locinfo: loc_598 ;
        if{IntOp i32, Some "#10"}: LocInfoE loc_598 ((LocInfoE loc_599 (i2v 1 i32)) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_600 (i2v 1 i32)))
        then
        locinfo: loc_521 ;
          Goto "#32"
        else
        locinfo: loc_521 ;
          Goto "#33"
      ]> $
      <[ "#6" :=
        locinfo: loc_511 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_607 (&(LocInfoE loc_608 ("n")))) ;
        locinfo: loc_513 ;
        Goto "#4"
      ]> $
      <[ "#7" :=
        locinfo: loc_590 ;
        if{IntOp i32, Some "#12"}: LocInfoE loc_590 ((LocInfoE loc_591 (use{IntOp i32} (LocInfoE loc_592 ("m")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_593 (i2v 1 i32)))
        then
        locinfo: loc_526 ;
          Goto "#30"
        else
        locinfo: loc_526 ;
          Goto "#31"
      ]> $
      <[ "#8" :=
        locinfo: loc_516 ;
        annot: (StopAnnot) ;
        expr: (LocInfoE loc_601 (&(LocInfoE loc_602 ("n")))) ;
        locinfo: loc_518 ;
        Goto "#5"
      ]> $
      <[ "#9" :=
        locinfo: loc_582 ;
        if{IntOp i32, Some "#14"}: LocInfoE loc_582 ((LocInfoE loc_583 (use{PtrOp} (LocInfoE loc_584 ("p1")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_585 (NULL)))
        then
        locinfo: loc_531 ;
          Goto "#28"
        else
        locinfo: loc_531 ;
          Goto "#29"
      ]> $∅
    )%E
  |}.
End code.
