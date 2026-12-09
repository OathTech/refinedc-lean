From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [tutorial/t08_tree.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "tutorial/t08_tree.c".
  Definition loc_2 : location_info := LocationInfo file_0 91 2 91 47.
  Definition loc_3 : location_info := LocationInfo file_0 91 9 91 46.
  Definition loc_4 : location_info := LocationInfo file_0 91 9 91 32.
  Definition loc_5 : location_info := LocationInfo file_0 91 33 91 37.
  Definition loc_6 : location_info := LocationInfo file_0 91 33 91 37.
  Definition loc_7 : location_info := LocationInfo file_0 91 39 91 45.
  Definition loc_8 : location_info := LocationInfo file_0 91 39 91 45.
  Definition loc_11 : location_info := LocationInfo file_1 172 2 172 24.
  Definition loc_12 : location_info := LocationInfo file_1 172 9 172 23.
  Definition loc_15 : location_info := LocationInfo file_1 180 2 180 50.
  Definition loc_16 : location_info := LocationInfo file_1 181 2 181 30.
  Definition loc_17 : location_info := LocationInfo file_1 182 2 182 18.
  Definition loc_18 : location_info := LocationInfo file_1 183 2 183 31.
  Definition loc_19 : location_info := LocationInfo file_1 184 2 184 14.
  Definition loc_20 : location_info := LocationInfo file_1 184 9 184 13.
  Definition loc_21 : location_info := LocationInfo file_1 184 9 184 13.
  Definition loc_22 : location_info := LocationInfo file_1 183 2 183 13.
  Definition loc_23 : location_info := LocationInfo file_1 183 2 183 6.
  Definition loc_24 : location_info := LocationInfo file_1 183 2 183 6.
  Definition loc_25 : location_info := LocationInfo file_1 183 16 183 30.
  Definition loc_26 : location_info := LocationInfo file_1 182 2 182 11.
  Definition loc_27 : location_info := LocationInfo file_1 182 2 182 6.
  Definition loc_28 : location_info := LocationInfo file_1 182 2 182 6.
  Definition loc_29 : location_info := LocationInfo file_1 182 14 182 17.
  Definition loc_30 : location_info := LocationInfo file_1 182 14 182 17.
  Definition loc_31 : location_info := LocationInfo file_1 181 2 181 12.
  Definition loc_32 : location_info := LocationInfo file_1 181 2 181 6.
  Definition loc_33 : location_info := LocationInfo file_1 181 2 181 6.
  Definition loc_34 : location_info := LocationInfo file_1 181 15 181 29.
  Definition loc_35 : location_info := LocationInfo file_1 180 22 180 49.
  Definition loc_36 : location_info := LocationInfo file_1 180 22 180 28.
  Definition loc_37 : location_info := LocationInfo file_1 180 22 180 28.
  Definition loc_38 : location_info := LocationInfo file_1 180 29 180 48.
  Definition loc_43 : location_info := LocationInfo file_1 192 2 192 50.
  Definition loc_44 : location_info := LocationInfo file_1 193 2 193 20.
  Definition loc_45 : location_info := LocationInfo file_1 194 2 194 18.
  Definition loc_46 : location_info := LocationInfo file_1 195 2 195 22.
  Definition loc_47 : location_info := LocationInfo file_1 196 2 196 14.
  Definition loc_48 : location_info := LocationInfo file_1 196 9 196 13.
  Definition loc_49 : location_info := LocationInfo file_1 196 9 196 13.
  Definition loc_50 : location_info := LocationInfo file_1 195 2 195 13.
  Definition loc_51 : location_info := LocationInfo file_1 195 2 195 6.
  Definition loc_52 : location_info := LocationInfo file_1 195 2 195 6.
  Definition loc_53 : location_info := LocationInfo file_1 195 16 195 21.
  Definition loc_54 : location_info := LocationInfo file_1 195 16 195 21.
  Definition loc_55 : location_info := LocationInfo file_1 194 2 194 11.
  Definition loc_56 : location_info := LocationInfo file_1 194 2 194 6.
  Definition loc_57 : location_info := LocationInfo file_1 194 2 194 6.
  Definition loc_58 : location_info := LocationInfo file_1 194 14 194 17.
  Definition loc_59 : location_info := LocationInfo file_1 194 14 194 17.
  Definition loc_60 : location_info := LocationInfo file_1 193 2 193 12.
  Definition loc_61 : location_info := LocationInfo file_1 193 2 193 6.
  Definition loc_62 : location_info := LocationInfo file_1 193 2 193 6.
  Definition loc_63 : location_info := LocationInfo file_1 193 15 193 19.
  Definition loc_64 : location_info := LocationInfo file_1 193 15 193 19.
  Definition loc_65 : location_info := LocationInfo file_1 192 22 192 49.
  Definition loc_66 : location_info := LocationInfo file_1 192 22 192 28.
  Definition loc_67 : location_info := LocationInfo file_1 192 22 192 28.
  Definition loc_68 : location_info := LocationInfo file_1 192 29 192 48.
  Definition loc_73 : location_info := LocationInfo file_1 204 2 208 3.
  Definition loc_74 : location_info := LocationInfo file_1 204 26 208 3.
  Definition loc_75 : location_info := LocationInfo file_1 205 4 205 29.
  Definition loc_76 : location_info := LocationInfo file_1 206 4 206 30.
  Definition loc_77 : location_info := LocationInfo file_1 207 4 207 35.
  Definition loc_78 : location_info := LocationInfo file_1 207 4 207 9.
  Definition loc_79 : location_info := LocationInfo file_1 207 4 207 9.
  Definition loc_80 : location_info := LocationInfo file_1 207 10 207 29.
  Definition loc_81 : location_info := LocationInfo file_1 207 31 207 33.
  Definition loc_82 : location_info := LocationInfo file_1 207 31 207 33.
  Definition loc_83 : location_info := LocationInfo file_1 207 32 207 33.
  Definition loc_84 : location_info := LocationInfo file_1 207 32 207 33.
  Definition loc_85 : location_info := LocationInfo file_1 206 4 206 13.
  Definition loc_86 : location_info := LocationInfo file_1 206 4 206 13.
  Definition loc_87 : location_info := LocationInfo file_1 206 14 206 28.
  Definition loc_88 : location_info := LocationInfo file_1 206 15 206 28.
  Definition loc_89 : location_info := LocationInfo file_1 206 16 206 20.
  Definition loc_90 : location_info := LocationInfo file_1 206 16 206 20.
  Definition loc_91 : location_info := LocationInfo file_1 206 18 206 19.
  Definition loc_92 : location_info := LocationInfo file_1 206 18 206 19.
  Definition loc_93 : location_info := LocationInfo file_1 205 4 205 13.
  Definition loc_94 : location_info := LocationInfo file_1 205 4 205 13.
  Definition loc_95 : location_info := LocationInfo file_1 205 14 205 27.
  Definition loc_96 : location_info := LocationInfo file_1 205 15 205 27.
  Definition loc_97 : location_info := LocationInfo file_1 205 16 205 20.
  Definition loc_98 : location_info := LocationInfo file_1 205 16 205 20.
  Definition loc_99 : location_info := LocationInfo file_1 205 18 205 19.
  Definition loc_100 : location_info := LocationInfo file_1 205 18 205 19.
  Definition loc_101 : location_info := LocationInfo file_1 204 2 208 3.
  Definition loc_102 : location_info := LocationInfo file_1 204 5 204 25.
  Definition loc_103 : location_info := LocationInfo file_1 204 5 204 7.
  Definition loc_104 : location_info := LocationInfo file_1 204 5 204 7.
  Definition loc_105 : location_info := LocationInfo file_1 204 6 204 7.
  Definition loc_106 : location_info := LocationInfo file_1 204 6 204 7.
  Definition loc_107 : location_info := LocationInfo file_1 204 11 204 25.
  Definition loc_110 : location_info := LocationInfo file_1 217 2 217 36.
  Definition loc_111 : location_info := LocationInfo file_1 218 2 218 30.
  Definition loc_112 : location_info := LocationInfo file_1 219 2 219 56.
  Definition loc_113 : location_info := LocationInfo file_1 220 2 220 39.
  Definition loc_114 : location_info := LocationInfo file_1 220 9 220 38.
  Definition loc_115 : location_info := LocationInfo file_1 220 9 220 19.
  Definition loc_116 : location_info := LocationInfo file_1 220 9 220 19.
  Definition loc_117 : location_info := LocationInfo file_1 220 20 220 34.
  Definition loc_118 : location_info := LocationInfo file_1 220 21 220 34.
  Definition loc_119 : location_info := LocationInfo file_1 220 22 220 26.
  Definition loc_120 : location_info := LocationInfo file_1 220 22 220 26.
  Definition loc_121 : location_info := LocationInfo file_1 220 24 220 25.
  Definition loc_122 : location_info := LocationInfo file_1 220 24 220 25.
  Definition loc_123 : location_info := LocationInfo file_1 220 36 220 37.
  Definition loc_124 : location_info := LocationInfo file_1 220 36 220 37.
  Definition loc_125 : location_info := LocationInfo file_1 219 20 219 56.
  Definition loc_126 : location_info := LocationInfo file_1 219 27 219 55.
  Definition loc_127 : location_info := LocationInfo file_1 219 27 219 37.
  Definition loc_128 : location_info := LocationInfo file_1 219 27 219 37.
  Definition loc_129 : location_info := LocationInfo file_1 219 38 219 51.
  Definition loc_130 : location_info := LocationInfo file_1 219 39 219 51.
  Definition loc_131 : location_info := LocationInfo file_1 219 40 219 44.
  Definition loc_132 : location_info := LocationInfo file_1 219 40 219 44.
  Definition loc_133 : location_info := LocationInfo file_1 219 42 219 43.
  Definition loc_134 : location_info := LocationInfo file_1 219 42 219 43.
  Definition loc_135 : location_info := LocationInfo file_1 219 53 219 54.
  Definition loc_136 : location_info := LocationInfo file_1 219 53 219 54.
  Definition loc_137 : location_info := LocationInfo file_1 219 2 219 56.
  Definition loc_138 : location_info := LocationInfo file_1 219 5 219 18.
  Definition loc_139 : location_info := LocationInfo file_1 219 5 219 6.
  Definition loc_140 : location_info := LocationInfo file_1 219 5 219 6.
  Definition loc_141 : location_info := LocationInfo file_1 219 9 219 18.
  Definition loc_142 : location_info := LocationInfo file_1 219 9 219 18.
  Definition loc_143 : location_info := LocationInfo file_1 219 9 219 13.
  Definition loc_144 : location_info := LocationInfo file_1 219 9 219 13.
  Definition loc_145 : location_info := LocationInfo file_1 219 11 219 12.
  Definition loc_146 : location_info := LocationInfo file_1 219 11 219 12.
  Definition loc_147 : location_info := LocationInfo file_1 218 21 218 30.
  Definition loc_148 : location_info := LocationInfo file_1 218 28 218 29.
  Definition loc_149 : location_info := LocationInfo file_1 218 2 218 30.
  Definition loc_150 : location_info := LocationInfo file_1 218 5 218 19.
  Definition loc_151 : location_info := LocationInfo file_1 218 5 218 14.
  Definition loc_152 : location_info := LocationInfo file_1 218 5 218 14.
  Definition loc_153 : location_info := LocationInfo file_1 218 5 218 9.
  Definition loc_154 : location_info := LocationInfo file_1 218 5 218 9.
  Definition loc_155 : location_info := LocationInfo file_1 218 7 218 8.
  Definition loc_156 : location_info := LocationInfo file_1 218 7 218 8.
  Definition loc_157 : location_info := LocationInfo file_1 218 18 218 19.
  Definition loc_158 : location_info := LocationInfo file_1 218 18 218 19.
  Definition loc_159 : location_info := LocationInfo file_1 217 27 217 36.
  Definition loc_160 : location_info := LocationInfo file_1 217 34 217 35.
  Definition loc_161 : location_info := LocationInfo file_1 217 2 217 36.
  Definition loc_162 : location_info := LocationInfo file_1 217 5 217 25.
  Definition loc_163 : location_info := LocationInfo file_1 217 5 217 7.
  Definition loc_164 : location_info := LocationInfo file_1 217 5 217 7.
  Definition loc_165 : location_info := LocationInfo file_1 217 6 217 7.
  Definition loc_166 : location_info := LocationInfo file_1 217 6 217 7.
  Definition loc_167 : location_info := LocationInfo file_1 217 11 217 25.
  Definition loc_170 : location_info := LocationInfo file_1 229 2 229 20.
  Definition loc_171 : location_info := LocationInfo file_1 235 2 242 3.
  Definition loc_172 : location_info := LocationInfo file_1 243 2 243 11.
  Definition loc_173 : location_info := LocationInfo file_1 243 9 243 10.
  Definition loc_174 : location_info := LocationInfo file_1 235 31 242 3.
  Definition loc_175 : location_info := LocationInfo file_1 236 4 236 34.
  Definition loc_176 : location_info := LocationInfo file_1 237 4 241 5.
  Definition loc_177 : location_info := LocationInfo file_1 237 23 239 5.
  Definition loc_178 : location_info := LocationInfo file_1 238 6 238 28.
  Definition loc_179 : location_info := LocationInfo file_1 238 6 238 9.
  Definition loc_180 : location_info := LocationInfo file_1 238 12 238 27.
  Definition loc_181 : location_info := LocationInfo file_1 238 13 238 27.
  Definition loc_182 : location_info := LocationInfo file_1 238 14 238 20.
  Definition loc_183 : location_info := LocationInfo file_1 238 14 238 20.
  Definition loc_184 : location_info := LocationInfo file_1 238 16 238 19.
  Definition loc_185 : location_info := LocationInfo file_1 238 16 238 19.
  Definition loc_186 : location_info := LocationInfo file_1 239 11 241 5.
  Definition loc_187 : location_info := LocationInfo file_1 240 6 240 29.
  Definition loc_188 : location_info := LocationInfo file_1 240 6 240 9.
  Definition loc_189 : location_info := LocationInfo file_1 240 12 240 28.
  Definition loc_190 : location_info := LocationInfo file_1 240 13 240 28.
  Definition loc_191 : location_info := LocationInfo file_1 240 14 240 20.
  Definition loc_192 : location_info := LocationInfo file_1 240 14 240 20.
  Definition loc_193 : location_info := LocationInfo file_1 240 16 240 19.
  Definition loc_194 : location_info := LocationInfo file_1 240 16 240 19.
  Definition loc_195 : location_info := LocationInfo file_1 237 7 237 22.
  Definition loc_196 : location_info := LocationInfo file_1 237 7 237 8.
  Definition loc_197 : location_info := LocationInfo file_1 237 7 237 8.
  Definition loc_198 : location_info := LocationInfo file_1 237 11 237 22.
  Definition loc_199 : location_info := LocationInfo file_1 237 11 237 22.
  Definition loc_200 : location_info := LocationInfo file_1 237 11 237 17.
  Definition loc_201 : location_info := LocationInfo file_1 237 11 237 17.
  Definition loc_202 : location_info := LocationInfo file_1 237 13 237 16.
  Definition loc_203 : location_info := LocationInfo file_1 237 13 237 16.
  Definition loc_204 : location_info := LocationInfo file_1 236 25 236 34.
  Definition loc_205 : location_info := LocationInfo file_1 236 32 236 33.
  Definition loc_206 : location_info := LocationInfo file_1 236 4 236 34.
  Definition loc_207 : location_info := LocationInfo file_1 236 7 236 23.
  Definition loc_208 : location_info := LocationInfo file_1 236 7 236 18.
  Definition loc_209 : location_info := LocationInfo file_1 236 7 236 18.
  Definition loc_210 : location_info := LocationInfo file_1 236 7 236 13.
  Definition loc_211 : location_info := LocationInfo file_1 236 7 236 13.
  Definition loc_212 : location_info := LocationInfo file_1 236 9 236 12.
  Definition loc_213 : location_info := LocationInfo file_1 236 9 236 12.
  Definition loc_214 : location_info := LocationInfo file_1 236 22 236 23.
  Definition loc_215 : location_info := LocationInfo file_1 236 22 236 23.
  Definition loc_216 : location_info := LocationInfo file_1 235 8 235 30.
  Definition loc_217 : location_info := LocationInfo file_1 235 8 235 12.
  Definition loc_218 : location_info := LocationInfo file_1 235 8 235 12.
  Definition loc_219 : location_info := LocationInfo file_1 235 9 235 12.
  Definition loc_220 : location_info := LocationInfo file_1 235 9 235 12.
  Definition loc_221 : location_info := LocationInfo file_1 235 16 235 30.
  Definition loc_222 : location_info := LocationInfo file_1 229 16 229 19.
  Definition loc_223 : location_info := LocationInfo file_1 229 17 229 19.
  Definition loc_224 : location_info := LocationInfo file_1 229 18 229 19.
  Definition loc_225 : location_info := LocationInfo file_1 229 18 229 19.
  Definition loc_230 : location_info := LocationInfo file_1 251 2 260 3.
  Definition loc_231 : location_info := LocationInfo file_1 251 26 253 3.
  Definition loc_232 : location_info := LocationInfo file_1 252 4 252 49.
  Definition loc_233 : location_info := LocationInfo file_1 252 4 252 6.
  Definition loc_234 : location_info := LocationInfo file_1 252 5 252 6.
  Definition loc_235 : location_info := LocationInfo file_1 252 5 252 6.
  Definition loc_236 : location_info := LocationInfo file_1 252 9 252 48.
  Definition loc_237 : location_info := LocationInfo file_1 252 9 252 13.
  Definition loc_238 : location_info := LocationInfo file_1 252 9 252 13.
  Definition loc_239 : location_info := LocationInfo file_1 252 14 252 28.
  Definition loc_240 : location_info := LocationInfo file_1 252 30 252 31.
  Definition loc_241 : location_info := LocationInfo file_1 252 30 252 31.
  Definition loc_242 : location_info := LocationInfo file_1 252 33 252 47.
  Definition loc_243 : location_info := LocationInfo file_1 253 9 260 3.
  Definition loc_244 : location_info := LocationInfo file_1 254 4 254 30.
  Definition loc_245 : location_info := LocationInfo file_1 255 4 259 5.
  Definition loc_246 : location_info := LocationInfo file_1 255 21 257 5.
  Definition loc_247 : location_info := LocationInfo file_1 256 6 256 35.
  Definition loc_248 : location_info := LocationInfo file_1 256 6 256 16.
  Definition loc_249 : location_info := LocationInfo file_1 256 6 256 16.
  Definition loc_250 : location_info := LocationInfo file_1 256 17 256 30.
  Definition loc_251 : location_info := LocationInfo file_1 256 18 256 30.
  Definition loc_252 : location_info := LocationInfo file_1 256 19 256 23.
  Definition loc_253 : location_info := LocationInfo file_1 256 19 256 23.
  Definition loc_254 : location_info := LocationInfo file_1 256 21 256 22.
  Definition loc_255 : location_info := LocationInfo file_1 256 21 256 22.
  Definition loc_256 : location_info := LocationInfo file_1 256 32 256 33.
  Definition loc_257 : location_info := LocationInfo file_1 256 32 256 33.
  Definition loc_258 : location_info := LocationInfo file_1 257 11 259 5.
  Definition loc_259 : location_info := LocationInfo file_1 258 6 258 36.
  Definition loc_260 : location_info := LocationInfo file_1 258 6 258 16.
  Definition loc_261 : location_info := LocationInfo file_1 258 6 258 16.
  Definition loc_262 : location_info := LocationInfo file_1 258 17 258 31.
  Definition loc_263 : location_info := LocationInfo file_1 258 18 258 31.
  Definition loc_264 : location_info := LocationInfo file_1 258 19 258 23.
  Definition loc_265 : location_info := LocationInfo file_1 258 19 258 23.
  Definition loc_266 : location_info := LocationInfo file_1 258 21 258 22.
  Definition loc_267 : location_info := LocationInfo file_1 258 21 258 22.
  Definition loc_268 : location_info := LocationInfo file_1 258 33 258 34.
  Definition loc_269 : location_info := LocationInfo file_1 258 33 258 34.
  Definition loc_270 : location_info := LocationInfo file_1 255 7 255 20.
  Definition loc_271 : location_info := LocationInfo file_1 255 7 255 8.
  Definition loc_272 : location_info := LocationInfo file_1 255 7 255 8.
  Definition loc_273 : location_info := LocationInfo file_1 255 11 255 20.
  Definition loc_274 : location_info := LocationInfo file_1 255 11 255 20.
  Definition loc_275 : location_info := LocationInfo file_1 255 11 255 15.
  Definition loc_276 : location_info := LocationInfo file_1 255 11 255 15.
  Definition loc_277 : location_info := LocationInfo file_1 255 13 255 14.
  Definition loc_278 : location_info := LocationInfo file_1 255 13 255 14.
  Definition loc_279 : location_info := LocationInfo file_1 254 23 254 30.
  Definition loc_281 : location_info := LocationInfo file_1 254 4 254 30.
  Definition loc_282 : location_info := LocationInfo file_1 254 7 254 21.
  Definition loc_283 : location_info := LocationInfo file_1 254 7 254 16.
  Definition loc_284 : location_info := LocationInfo file_1 254 7 254 16.
  Definition loc_285 : location_info := LocationInfo file_1 254 7 254 11.
  Definition loc_286 : location_info := LocationInfo file_1 254 7 254 11.
  Definition loc_287 : location_info := LocationInfo file_1 254 9 254 10.
  Definition loc_288 : location_info := LocationInfo file_1 254 9 254 10.
  Definition loc_289 : location_info := LocationInfo file_1 254 20 254 21.
  Definition loc_290 : location_info := LocationInfo file_1 254 20 254 21.
  Definition loc_291 : location_info := LocationInfo file_1 251 5 251 25.
  Definition loc_292 : location_info := LocationInfo file_1 251 5 251 7.
  Definition loc_293 : location_info := LocationInfo file_1 251 5 251 7.
  Definition loc_294 : location_info := LocationInfo file_1 251 6 251 7.
  Definition loc_295 : location_info := LocationInfo file_1 251 6 251 7.
  Definition loc_296 : location_info := LocationInfo file_1 251 11 251 25.
  Definition loc_299 : location_info := LocationInfo file_1 268 2 268 20.
  Definition loc_300 : location_info := LocationInfo file_1 273 2 280 3.
  Definition loc_301 : location_info := LocationInfo file_1 282 2 282 49.
  Definition loc_302 : location_info := LocationInfo file_1 282 2 282 6.
  Definition loc_303 : location_info := LocationInfo file_1 282 3 282 6.
  Definition loc_304 : location_info := LocationInfo file_1 282 3 282 6.
  Definition loc_305 : location_info := LocationInfo file_1 282 9 282 48.
  Definition loc_306 : location_info := LocationInfo file_1 282 9 282 13.
  Definition loc_307 : location_info := LocationInfo file_1 282 9 282 13.
  Definition loc_308 : location_info := LocationInfo file_1 282 14 282 28.
  Definition loc_309 : location_info := LocationInfo file_1 282 30 282 31.
  Definition loc_310 : location_info := LocationInfo file_1 282 30 282 31.
  Definition loc_311 : location_info := LocationInfo file_1 282 33 282 47.
  Definition loc_312 : location_info := LocationInfo file_1 273 31 280 3.
  Definition loc_313 : location_info := LocationInfo file_1 274 4 274 32.
  Definition loc_314 : location_info := LocationInfo file_1 275 4 279 5.
  Definition loc_315 : location_info := LocationInfo file_1 275 23 277 5.
  Definition loc_316 : location_info := LocationInfo file_1 276 6 276 28.
  Definition loc_317 : location_info := LocationInfo file_1 276 6 276 9.
  Definition loc_318 : location_info := LocationInfo file_1 276 12 276 27.
  Definition loc_319 : location_info := LocationInfo file_1 276 13 276 27.
  Definition loc_320 : location_info := LocationInfo file_1 276 14 276 20.
  Definition loc_321 : location_info := LocationInfo file_1 276 14 276 20.
  Definition loc_322 : location_info := LocationInfo file_1 276 16 276 19.
  Definition loc_323 : location_info := LocationInfo file_1 276 16 276 19.
  Definition loc_324 : location_info := LocationInfo file_1 277 11 279 5.
  Definition loc_325 : location_info := LocationInfo file_1 278 6 278 29.
  Definition loc_326 : location_info := LocationInfo file_1 278 6 278 9.
  Definition loc_327 : location_info := LocationInfo file_1 278 12 278 28.
  Definition loc_328 : location_info := LocationInfo file_1 278 13 278 28.
  Definition loc_329 : location_info := LocationInfo file_1 278 14 278 20.
  Definition loc_330 : location_info := LocationInfo file_1 278 14 278 20.
  Definition loc_331 : location_info := LocationInfo file_1 278 16 278 19.
  Definition loc_332 : location_info := LocationInfo file_1 278 16 278 19.
  Definition loc_333 : location_info := LocationInfo file_1 275 7 275 22.
  Definition loc_334 : location_info := LocationInfo file_1 275 7 275 8.
  Definition loc_335 : location_info := LocationInfo file_1 275 7 275 8.
  Definition loc_336 : location_info := LocationInfo file_1 275 11 275 22.
  Definition loc_337 : location_info := LocationInfo file_1 275 11 275 22.
  Definition loc_338 : location_info := LocationInfo file_1 275 11 275 17.
  Definition loc_339 : location_info := LocationInfo file_1 275 11 275 17.
  Definition loc_340 : location_info := LocationInfo file_1 275 13 275 16.
  Definition loc_341 : location_info := LocationInfo file_1 275 13 275 16.
  Definition loc_342 : location_info := LocationInfo file_1 274 25 274 32.
  Definition loc_344 : location_info := LocationInfo file_1 274 4 274 32.
  Definition loc_345 : location_info := LocationInfo file_1 274 7 274 23.
  Definition loc_346 : location_info := LocationInfo file_1 274 7 274 18.
  Definition loc_347 : location_info := LocationInfo file_1 274 7 274 18.
  Definition loc_348 : location_info := LocationInfo file_1 274 7 274 13.
  Definition loc_349 : location_info := LocationInfo file_1 274 7 274 13.
  Definition loc_350 : location_info := LocationInfo file_1 274 9 274 12.
  Definition loc_351 : location_info := LocationInfo file_1 274 9 274 12.
  Definition loc_352 : location_info := LocationInfo file_1 274 22 274 23.
  Definition loc_353 : location_info := LocationInfo file_1 274 22 274 23.
  Definition loc_354 : location_info := LocationInfo file_1 273 8 273 30.
  Definition loc_355 : location_info := LocationInfo file_1 273 8 273 12.
  Definition loc_356 : location_info := LocationInfo file_1 273 8 273 12.
  Definition loc_357 : location_info := LocationInfo file_1 273 9 273 12.
  Definition loc_358 : location_info := LocationInfo file_1 273 9 273 12.
  Definition loc_359 : location_info := LocationInfo file_1 273 16 273 30.
  Definition loc_360 : location_info := LocationInfo file_1 268 16 268 19.
  Definition loc_361 : location_info := LocationInfo file_1 268 17 268 19.
  Definition loc_362 : location_info := LocationInfo file_1 268 18 268 19.
  Definition loc_363 : location_info := LocationInfo file_1 268 18 268 19.
  Definition loc_368 : location_info := LocationInfo file_1 292 4 294 5.
  Definition loc_369 : location_info := LocationInfo file_1 295 4 295 36.
  Definition loc_370 : location_info := LocationInfo file_1 295 11 295 35.
  Definition loc_371 : location_info := LocationInfo file_1 295 11 295 19.
  Definition loc_372 : location_info := LocationInfo file_1 295 11 295 19.
  Definition loc_373 : location_info := LocationInfo file_1 295 20 295 34.
  Definition loc_374 : location_info := LocationInfo file_1 295 21 295 34.
  Definition loc_375 : location_info := LocationInfo file_1 295 22 295 26.
  Definition loc_376 : location_info := LocationInfo file_1 295 22 295 26.
  Definition loc_377 : location_info := LocationInfo file_1 295 24 295 25.
  Definition loc_378 : location_info := LocationInfo file_1 295 24 295 25.
  Definition loc_379 : location_info := LocationInfo file_1 292 38 294 5.
  Definition loc_380 : location_info := LocationInfo file_1 293 8 293 25.
  Definition loc_381 : location_info := LocationInfo file_1 293 15 293 24.
  Definition loc_382 : location_info := LocationInfo file_1 293 15 293 24.
  Definition loc_383 : location_info := LocationInfo file_1 293 15 293 19.
  Definition loc_384 : location_info := LocationInfo file_1 293 15 293 19.
  Definition loc_385 : location_info := LocationInfo file_1 293 17 293 18.
  Definition loc_386 : location_info := LocationInfo file_1 293 17 293 18.
  Definition loc_387 : location_info := LocationInfo file_1 292 4 294 5.
  Definition loc_388 : location_info := LocationInfo file_1 292 7 292 36.
  Definition loc_389 : location_info := LocationInfo file_1 292 7 292 18.
  Definition loc_390 : location_info := LocationInfo file_1 292 7 292 18.
  Definition loc_391 : location_info := LocationInfo file_1 292 7 292 11.
  Definition loc_392 : location_info := LocationInfo file_1 292 7 292 11.
  Definition loc_393 : location_info := LocationInfo file_1 292 9 292 10.
  Definition loc_394 : location_info := LocationInfo file_1 292 9 292 10.
  Definition loc_395 : location_info := LocationInfo file_1 292 22 292 36.
  Definition loc_398 : location_info := LocationInfo file_1 304 2 304 13.
  Definition loc_399 : location_info := LocationInfo file_1 305 2 305 8.
  Definition loc_400 : location_info := LocationInfo file_1 306 2 308 3.
  Definition loc_401 : location_info := LocationInfo file_1 310 2 324 3.
  Definition loc_402 : location_info := LocationInfo file_1 310 21 320 3.
  Definition loc_403 : location_info := LocationInfo file_1 311 4 319 5.
  Definition loc_404 : location_info := LocationInfo file_1 311 36 315 5.
  Definition loc_405 : location_info := LocationInfo file_1 312 6 312 32.
  Definition loc_406 : location_info := LocationInfo file_1 313 6 313 29.
  Definition loc_407 : location_info := LocationInfo file_1 314 6 314 20.
  Definition loc_408 : location_info := LocationInfo file_1 314 6 314 15.
  Definition loc_409 : location_info := LocationInfo file_1 314 6 314 10.
  Definition loc_410 : location_info := LocationInfo file_1 314 6 314 10.
  Definition loc_411 : location_info := LocationInfo file_1 314 8 314 9.
  Definition loc_412 : location_info := LocationInfo file_1 314 8 314 9.
  Definition loc_413 : location_info := LocationInfo file_1 314 18 314 19.
  Definition loc_414 : location_info := LocationInfo file_1 314 18 314 19.
  Definition loc_415 : location_info := LocationInfo file_1 313 6 313 12.
  Definition loc_416 : location_info := LocationInfo file_1 313 6 313 12.
  Definition loc_417 : location_info := LocationInfo file_1 313 13 313 24.
  Definition loc_418 : location_info := LocationInfo file_1 313 14 313 24.
  Definition loc_419 : location_info := LocationInfo file_1 313 14 313 18.
  Definition loc_420 : location_info := LocationInfo file_1 313 14 313 18.
  Definition loc_421 : location_info := LocationInfo file_1 313 16 313 17.
  Definition loc_422 : location_info := LocationInfo file_1 313 16 313 17.
  Definition loc_423 : location_info := LocationInfo file_1 313 26 313 27.
  Definition loc_424 : location_info := LocationInfo file_1 313 26 313 27.
  Definition loc_425 : location_info := LocationInfo file_1 312 6 312 7.
  Definition loc_426 : location_info := LocationInfo file_1 312 10 312 31.
  Definition loc_427 : location_info := LocationInfo file_1 312 10 312 18.
  Definition loc_428 : location_info := LocationInfo file_1 312 10 312 18.
  Definition loc_429 : location_info := LocationInfo file_1 312 19 312 30.
  Definition loc_430 : location_info := LocationInfo file_1 312 20 312 30.
  Definition loc_431 : location_info := LocationInfo file_1 312 20 312 24.
  Definition loc_432 : location_info := LocationInfo file_1 312 20 312 24.
  Definition loc_433 : location_info := LocationInfo file_1 312 22 312 23.
  Definition loc_434 : location_info := LocationInfo file_1 312 22 312 23.
  Definition loc_435 : location_info := LocationInfo file_1 315 11 319 5.
  Definition loc_436 : location_info := LocationInfo file_1 316 6 316 24.
  Definition loc_437 : location_info := LocationInfo file_1 317 6 317 37.
  Definition loc_438 : location_info := LocationInfo file_1 318 6 318 15.
  Definition loc_439 : location_info := LocationInfo file_1 318 6 318 8.
  Definition loc_440 : location_info := LocationInfo file_1 318 7 318 8.
  Definition loc_441 : location_info := LocationInfo file_1 318 7 318 8.
  Definition loc_442 : location_info := LocationInfo file_1 318 11 318 14.
  Definition loc_443 : location_info := LocationInfo file_1 318 11 318 14.
  Definition loc_444 : location_info := LocationInfo file_1 317 6 317 11.
  Definition loc_445 : location_info := LocationInfo file_1 317 6 317 11.
  Definition loc_446 : location_info := LocationInfo file_1 317 12 317 31.
  Definition loc_447 : location_info := LocationInfo file_1 317 33 317 35.
  Definition loc_448 : location_info := LocationInfo file_1 317 33 317 35.
  Definition loc_449 : location_info := LocationInfo file_1 317 34 317 35.
  Definition loc_450 : location_info := LocationInfo file_1 317 34 317 35.
  Definition loc_451 : location_info := LocationInfo file_1 316 6 316 9.
  Definition loc_452 : location_info := LocationInfo file_1 316 12 316 23.
  Definition loc_453 : location_info := LocationInfo file_1 316 12 316 23.
  Definition loc_454 : location_info := LocationInfo file_1 316 12 316 16.
  Definition loc_455 : location_info := LocationInfo file_1 316 12 316 16.
  Definition loc_456 : location_info := LocationInfo file_1 316 14 316 15.
  Definition loc_457 : location_info := LocationInfo file_1 316 14 316 15.
  Definition loc_458 : location_info := LocationInfo file_1 311 7 311 35.
  Definition loc_459 : location_info := LocationInfo file_1 311 7 311 17.
  Definition loc_460 : location_info := LocationInfo file_1 311 7 311 17.
  Definition loc_461 : location_info := LocationInfo file_1 311 7 311 11.
  Definition loc_462 : location_info := LocationInfo file_1 311 7 311 11.
  Definition loc_463 : location_info := LocationInfo file_1 311 9 311 10.
  Definition loc_464 : location_info := LocationInfo file_1 311 9 311 10.
  Definition loc_465 : location_info := LocationInfo file_1 311 21 311 35.
  Definition loc_466 : location_info := LocationInfo file_1 320 9 324 3.
  Definition loc_467 : location_info := LocationInfo file_1 320 26 322 3.
  Definition loc_468 : location_info := LocationInfo file_1 321 4 321 27.
  Definition loc_469 : location_info := LocationInfo file_1 321 4 321 10.
  Definition loc_470 : location_info := LocationInfo file_1 321 4 321 10.
  Definition loc_471 : location_info := LocationInfo file_1 321 11 321 22.
  Definition loc_472 : location_info := LocationInfo file_1 321 12 321 22.
  Definition loc_473 : location_info := LocationInfo file_1 321 12 321 16.
  Definition loc_474 : location_info := LocationInfo file_1 321 12 321 16.
  Definition loc_475 : location_info := LocationInfo file_1 321 14 321 15.
  Definition loc_476 : location_info := LocationInfo file_1 321 14 321 15.
  Definition loc_477 : location_info := LocationInfo file_1 321 24 321 25.
  Definition loc_478 : location_info := LocationInfo file_1 321 24 321 25.
  Definition loc_479 : location_info := LocationInfo file_1 322 9 324 3.
  Definition loc_480 : location_info := LocationInfo file_1 323 4 323 28.
  Definition loc_481 : location_info := LocationInfo file_1 323 4 323 10.
  Definition loc_482 : location_info := LocationInfo file_1 323 4 323 10.
  Definition loc_483 : location_info := LocationInfo file_1 323 11 323 23.
  Definition loc_484 : location_info := LocationInfo file_1 323 12 323 23.
  Definition loc_485 : location_info := LocationInfo file_1 323 12 323 16.
  Definition loc_486 : location_info := LocationInfo file_1 323 12 323 16.
  Definition loc_487 : location_info := LocationInfo file_1 323 14 323 15.
  Definition loc_488 : location_info := LocationInfo file_1 323 14 323 15.
  Definition loc_489 : location_info := LocationInfo file_1 323 25 323 26.
  Definition loc_490 : location_info := LocationInfo file_1 323 25 323 26.
  Definition loc_491 : location_info := LocationInfo file_1 320 12 320 25.
  Definition loc_492 : location_info := LocationInfo file_1 320 12 320 13.
  Definition loc_493 : location_info := LocationInfo file_1 320 12 320 13.
  Definition loc_494 : location_info := LocationInfo file_1 320 16 320 25.
  Definition loc_495 : location_info := LocationInfo file_1 320 16 320 25.
  Definition loc_496 : location_info := LocationInfo file_1 320 16 320 20.
  Definition loc_497 : location_info := LocationInfo file_1 320 16 320 20.
  Definition loc_498 : location_info := LocationInfo file_1 320 18 320 19.
  Definition loc_499 : location_info := LocationInfo file_1 320 18 320 19.
  Definition loc_500 : location_info := LocationInfo file_1 310 5 310 19.
  Definition loc_501 : location_info := LocationInfo file_1 310 5 310 6.
  Definition loc_502 : location_info := LocationInfo file_1 310 5 310 6.
  Definition loc_503 : location_info := LocationInfo file_1 310 10 310 19.
  Definition loc_504 : location_info := LocationInfo file_1 310 10 310 19.
  Definition loc_505 : location_info := LocationInfo file_1 310 10 310 14.
  Definition loc_506 : location_info := LocationInfo file_1 310 10 310 14.
  Definition loc_507 : location_info := LocationInfo file_1 310 12 310 13.
  Definition loc_508 : location_info := LocationInfo file_1 310 12 310 13.
  Definition loc_509 : location_info := LocationInfo file_1 306 27 308 3.
  Definition loc_510 : location_info := LocationInfo file_1 307 4 307 11.
  Definition loc_512 : location_info := LocationInfo file_1 306 2 308 3.
  Definition loc_513 : location_info := LocationInfo file_1 306 5 306 25.
  Definition loc_514 : location_info := LocationInfo file_1 306 5 306 7.
  Definition loc_515 : location_info := LocationInfo file_1 306 5 306 7.
  Definition loc_516 : location_info := LocationInfo file_1 306 6 306 7.
  Definition loc_517 : location_info := LocationInfo file_1 306 6 306 7.
  Definition loc_518 : location_info := LocationInfo file_1 306 11 306 25.
  Definition loc_521 : location_info := LocationInfo file_1 332 2 332 17.
  Definition loc_522 : location_info := LocationInfo file_1 332 9 332 16.
  Definition loc_523 : location_info := LocationInfo file_1 332 9 332 14.
  Definition loc_524 : location_info := LocationInfo file_1 332 9 332 14.
  Definition loc_527 : location_info := LocationInfo file_1 341 2 341 19.
  Definition loc_528 : location_info := LocationInfo file_1 341 9 341 18.
  Definition loc_529 : location_info := LocationInfo file_1 341 9 341 13.
  Definition loc_530 : location_info := LocationInfo file_1 341 9 341 13.
  Definition loc_531 : location_info := LocationInfo file_1 341 14 341 17.
  Definition loc_532 : location_info := LocationInfo file_1 341 14 341 17.
  Definition loc_535 : location_info := LocationInfo file_1 349 2 349 15.
  Definition loc_536 : location_info := LocationInfo file_1 349 2 349 11.
  Definition loc_537 : location_info := LocationInfo file_1 349 2 349 11.
  Definition loc_538 : location_info := LocationInfo file_1 349 12 349 13.
  Definition loc_539 : location_info := LocationInfo file_1 349 12 349 13.
  Definition loc_542 : location_info := LocationInfo file_1 359 2 359 22.
  Definition loc_543 : location_info := LocationInfo file_1 359 9 359 21.
  Definition loc_544 : location_info := LocationInfo file_1 359 9 359 15.
  Definition loc_545 : location_info := LocationInfo file_1 359 9 359 15.
  Definition loc_546 : location_info := LocationInfo file_1 359 16 359 17.
  Definition loc_547 : location_info := LocationInfo file_1 359 16 359 17.
  Definition loc_548 : location_info := LocationInfo file_1 359 19 359 20.
  Definition loc_549 : location_info := LocationInfo file_1 359 19 359 20.
  Definition loc_552 : location_info := LocationInfo file_1 368 2 368 15.
  Definition loc_553 : location_info := LocationInfo file_1 368 2 368 8.
  Definition loc_554 : location_info := LocationInfo file_1 368 2 368 8.
  Definition loc_555 : location_info := LocationInfo file_1 368 9 368 10.
  Definition loc_556 : location_info := LocationInfo file_1 368 9 368 10.
  Definition loc_557 : location_info := LocationInfo file_1 368 12 368 13.
  Definition loc_558 : location_info := LocationInfo file_1 368 12 368 13.
  Definition loc_561 : location_info := LocationInfo file_1 377 2 377 15.
  Definition loc_562 : location_info := LocationInfo file_1 377 2 377 8.
  Definition loc_563 : location_info := LocationInfo file_1 377 2 377 8.
  Definition loc_564 : location_info := LocationInfo file_1 377 9 377 10.
  Definition loc_565 : location_info := LocationInfo file_1 377 9 377 10.
  Definition loc_566 : location_info := LocationInfo file_1 377 12 377 13.
  Definition loc_567 : location_info := LocationInfo file_1 377 12 377 13.
  Definition loc_570 : location_info := LocationInfo file_1 384 2 384 22.
  Definition loc_571 : location_info := LocationInfo file_1 385 2 385 15.
  Definition loc_572 : location_info := LocationInfo file_1 389 2 389 17.
  Definition loc_573 : location_info := LocationInfo file_1 391 2 391 25.
  Definition loc_574 : location_info := LocationInfo file_1 392 2 392 25.
  Definition loc_575 : location_info := LocationInfo file_1 394 2 394 17.
  Definition loc_576 : location_info := LocationInfo file_1 397 2 397 17.
  Definition loc_577 : location_info := LocationInfo file_1 398 2 398 25.
  Definition loc_578 : location_info := LocationInfo file_1 400 2 400 17.
  Definition loc_579 : location_info := LocationInfo file_1 403 2 403 17.
  Definition loc_580 : location_info := LocationInfo file_1 405 2 405 11.
  Definition loc_581 : location_info := LocationInfo file_1 405 9 405 10.
  Definition loc_582 : location_info := LocationInfo file_1 403 2 403 12.
  Definition loc_583 : location_info := LocationInfo file_1 403 2 403 12.
  Definition loc_584 : location_info := LocationInfo file_1 403 13 403 15.
  Definition loc_585 : location_info := LocationInfo file_1 403 14 403 15.
  Definition loc_586 : location_info := LocationInfo file_1 400 2 400 9.
  Definition loc_587 : location_info := LocationInfo file_1 400 2 400 9.
  Definition loc_588 : location_info := LocationInfo file_1 400 10 400 12.
  Definition loc_589 : location_info := LocationInfo file_1 400 11 400 12.
  Definition loc_590 : location_info := LocationInfo file_1 400 14 400 15.
  Definition loc_591 : location_info := LocationInfo file_1 398 9 398 23.
  Definition loc_592 : location_info := LocationInfo file_1 398 9 398 16.
  Definition loc_593 : location_info := LocationInfo file_1 398 9 398 16.
  Definition loc_594 : location_info := LocationInfo file_1 398 17 398 19.
  Definition loc_595 : location_info := LocationInfo file_1 398 18 398 19.
  Definition loc_596 : location_info := LocationInfo file_1 398 21 398 22.
  Definition loc_597 : location_info := LocationInfo file_1 397 2 397 9.
  Definition loc_598 : location_info := LocationInfo file_1 397 2 397 9.
  Definition loc_599 : location_info := LocationInfo file_1 397 10 397 12.
  Definition loc_600 : location_info := LocationInfo file_1 397 11 397 12.
  Definition loc_601 : location_info := LocationInfo file_1 397 14 397 15.
  Definition loc_602 : location_info := LocationInfo file_1 394 2 394 9.
  Definition loc_603 : location_info := LocationInfo file_1 394 2 394 9.
  Definition loc_604 : location_info := LocationInfo file_1 394 10 394 12.
  Definition loc_605 : location_info := LocationInfo file_1 394 11 394 12.
  Definition loc_606 : location_info := LocationInfo file_1 394 14 394 15.
  Definition loc_607 : location_info := LocationInfo file_1 392 9 392 23.
  Definition loc_608 : location_info := LocationInfo file_1 392 9 392 16.
  Definition loc_609 : location_info := LocationInfo file_1 392 9 392 16.
  Definition loc_610 : location_info := LocationInfo file_1 392 17 392 19.
  Definition loc_611 : location_info := LocationInfo file_1 392 18 392 19.
  Definition loc_612 : location_info := LocationInfo file_1 392 21 392 22.
  Definition loc_613 : location_info := LocationInfo file_1 391 9 391 23.
  Definition loc_614 : location_info := LocationInfo file_1 391 9 391 16.
  Definition loc_615 : location_info := LocationInfo file_1 391 9 391 16.
  Definition loc_616 : location_info := LocationInfo file_1 391 17 391 19.
  Definition loc_617 : location_info := LocationInfo file_1 391 18 391 19.
  Definition loc_618 : location_info := LocationInfo file_1 391 21 391 22.
  Definition loc_619 : location_info := LocationInfo file_1 389 2 389 9.
  Definition loc_620 : location_info := LocationInfo file_1 389 2 389 9.
  Definition loc_621 : location_info := LocationInfo file_1 389 10 389 12.
  Definition loc_622 : location_info := LocationInfo file_1 389 11 389 12.
  Definition loc_623 : location_info := LocationInfo file_1 389 14 389 15.
  Definition loc_624 : location_info := LocationInfo file_1 385 2 385 3.
  Definition loc_625 : location_info := LocationInfo file_1 385 6 385 14.
  Definition loc_626 : location_info := LocationInfo file_1 385 6 385 11.
  Definition loc_627 : location_info := LocationInfo file_1 385 6 385 11.
  Definition loc_628 : location_info := LocationInfo file_1 385 12 385 13.
  Definition loc_629 : location_info := LocationInfo file_1 384 13 384 21.
  Definition loc_630 : location_info := LocationInfo file_1 384 13 384 19.
  Definition loc_631 : location_info := LocationInfo file_1 384 13 384 19.

  (* Definition of struct [__cerbty_unnamed_tag_520]. *)
  Program Definition struct___cerbty_unnamed_tag_520 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [tree]. *)
  Program Definition struct_tree := {|
    sl_members := [
      (Some "left", void*);
      (Some "right", void*);
      (Some "key", it_layout i32);
      (None, Layout 4%nat 0%nat)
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

  (* Definition of function [empty]. *)
  Definition impl_empty : function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (NULL))
      ]> $∅
    )%E
  |}.

  (* Definition of function [init]. *)
  Definition impl_init (global_talloc : loc): function := {|
    f_args := [
      ("key", it_layout i32)
    ];
    f_local_vars := [
      ("node", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "node" <-{ PtrOp }
          LocInfoE loc_35 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_35 (Call (LocInfoE loc_37 (global_talloc)) [@{expr} LocInfoE loc_38 (i2v (layout_of struct_tree).(ly_size) size_t) ]))) ;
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
      ]> $∅
    )%E
  |}.

  (* Definition of function [node]. *)
  Definition impl_node (global_talloc : loc): function := {|
    f_args := [
      ("left", void*);
      ("key", it_layout i32);
      ("right", void*)
    ];
    f_local_vars := [
      ("node", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "node" <-{ PtrOp }
          LocInfoE loc_65 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_65 (Call (LocInfoE loc_67 (global_talloc)) [@{expr} LocInfoE loc_68 (i2v (layout_of struct_tree).(ly_size) size_t) ]))) ;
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
      ]> $∅
    )%E
  |}.

  (* Definition of function [free_tree]. *)
  Definition impl_free_tree (global_free_tree global_tfree : loc): function := {|
    f_args := [
      ("t", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_102 ;
        if{IntOp i32, None}: LocInfoE loc_102 ((LocInfoE loc_103 (use{PtrOp} (LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("t")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_107 (NULL)))
        then
        locinfo: loc_75 ;
          Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_75 ;
        expr: (LocInfoE loc_75 (Call (LocInfoE loc_94 (global_free_tree)) [@{expr} LocInfoE loc_95 (&(LocInfoE loc_96 ((LocInfoE loc_97 (!{PtrOp} (LocInfoE loc_99 (!{PtrOp} (LocInfoE loc_100 ("t")))))) at{struct_tree} "left"))) ])) ;
        locinfo: loc_76 ;
        expr: (LocInfoE loc_76 (Call (LocInfoE loc_86 (global_free_tree)) [@{expr} LocInfoE loc_87 (&(LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_91 (!{PtrOp} (LocInfoE loc_92 ("t")))))) at{struct_tree} "right"))) ])) ;
        locinfo: loc_77 ;
        expr: (LocInfoE loc_77 (Call (LocInfoE loc_79 (global_tfree)) [@{expr} LocInfoE loc_80 (i2v (layout_of struct_tree).(ly_size) size_t) ;
        LocInfoE loc_81 (use{PtrOp} (LocInfoE loc_83 (!{PtrOp} (LocInfoE loc_84 ("t"))))) ])) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [member_rec]. *)
  Definition impl_member_rec (global_member_rec : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_162 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_162 ((LocInfoE loc_163 (use{PtrOp} (LocInfoE loc_165 (!{PtrOp} (LocInfoE loc_166 ("t")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_167 (NULL)))
        then
        locinfo: loc_159 ;
          Goto "#8"
        else
        locinfo: loc_150 ;
          Goto "#9"
      ]> $
      <[ "#1" :=
        locinfo: loc_150 ;
        if{IntOp i32, Some "#2"}: LocInfoE loc_150 ((LocInfoE loc_151 (use{IntOp i32} (LocInfoE loc_152 ((LocInfoE loc_153 (!{PtrOp} (LocInfoE loc_155 (!{PtrOp} (LocInfoE loc_156 ("t")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_157 (use{IntOp i32} (LocInfoE loc_158 ("k")))))
        then
        locinfo: loc_147 ;
          Goto "#6"
        else
        locinfo: loc_138 ;
          Goto "#7"
      ]> $
      <[ "#2" :=
        locinfo: loc_138 ;
        if{IntOp i32, Some "#3"}: LocInfoE loc_138 ((LocInfoE loc_139 (use{IntOp i32} (LocInfoE loc_140 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_141 (use{IntOp i32} (LocInfoE loc_142 ((LocInfoE loc_143 (!{PtrOp} (LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_125 ;
          Goto "#4"
        else
        locinfo: loc_113 ;
          Goto "#5"
      ]> $
      <[ "#3" :=
        locinfo: loc_113 ;
        Return (LocInfoE loc_114 (Call (LocInfoE loc_116 (global_member_rec)) [@{expr} LocInfoE loc_117 (&(LocInfoE loc_118 ((LocInfoE loc_119 (!{PtrOp} (LocInfoE loc_121 (!{PtrOp} (LocInfoE loc_122 ("t")))))) at{struct_tree} "right"))) ;
               LocInfoE loc_123 (use{IntOp i32} (LocInfoE loc_124 ("k"))) ]))
      ]> $
      <[ "#4" :=
        locinfo: loc_125 ;
        Return (LocInfoE loc_126 (Call (LocInfoE loc_128 (global_member_rec)) [@{expr} LocInfoE loc_129 (&(LocInfoE loc_130 ((LocInfoE loc_131 (!{PtrOp} (LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("t")))))) at{struct_tree} "left"))) ;
               LocInfoE loc_135 (use{IntOp i32} (LocInfoE loc_136 ("k"))) ]))
      ]> $
      <[ "#5" :=
        locinfo: loc_113 ;
        Goto "#3"
      ]> $
      <[ "#6" :=
        locinfo: loc_147 ;
        Return (LocInfoE loc_148 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_148 (i2v 1 i32))))
      ]> $
      <[ "#7" :=
        locinfo: loc_138 ;
        Goto "#2"
      ]> $
      <[ "#8" :=
        locinfo: loc_159 ;
        Return (LocInfoE loc_160 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_160 (i2v 0 i32))))
      ]> $
      <[ "#9" :=
        locinfo: loc_150 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [member]. *)
  Definition impl_member : function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
      ("cur", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_222 (&(LocInfoE loc_224 (!{PtrOp} (LocInfoE loc_225 ("t"))))) ;
        locinfo: loc_171 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_216 ;
        if{IntOp i32, None}: LocInfoE loc_216 ((LocInfoE loc_217 (use{PtrOp} (LocInfoE loc_219 (!{PtrOp} (LocInfoE loc_220 ("cur")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_221 (NULL)))
        then
        locinfo: loc_207 ;
          Goto "#2"
        else
        locinfo: loc_172 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_207 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_207 ((LocInfoE loc_208 (use{IntOp i32} (LocInfoE loc_209 ((LocInfoE loc_210 (!{PtrOp} (LocInfoE loc_212 (!{PtrOp} (LocInfoE loc_213 ("cur")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_214 (use{IntOp i32} (LocInfoE loc_215 ("k")))))
        then
        locinfo: loc_204 ;
          Goto "#7"
        else
        locinfo: loc_195 ;
          Goto "#8"
      ]> $
      <[ "#3" :=
        locinfo: loc_172 ;
        Return (LocInfoE loc_173 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_173 (i2v 0 i32))))
      ]> $
      <[ "#4" :=
        locinfo: loc_195 ;
        if{IntOp i32, None}: LocInfoE loc_195 ((LocInfoE loc_196 (use{IntOp i32} (LocInfoE loc_197 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_198 (use{IntOp i32} (LocInfoE loc_199 ((LocInfoE loc_200 (!{PtrOp} (LocInfoE loc_202 (!{PtrOp} (LocInfoE loc_203 ("cur")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_178 ;
          Goto "#5"
        else
        locinfo: loc_187 ;
          Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_178 ;
        LocInfoE loc_179 ("cur") <-{ PtrOp }
          LocInfoE loc_180 (&(LocInfoE loc_181 ((LocInfoE loc_182 (!{PtrOp} (LocInfoE loc_184 (!{PtrOp} (LocInfoE loc_185 ("cur")))))) at{struct_tree} "left"))) ;
        locinfo: loc_171 ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        locinfo: loc_187 ;
        LocInfoE loc_188 ("cur") <-{ PtrOp }
          LocInfoE loc_189 (&(LocInfoE loc_190 ((LocInfoE loc_191 (!{PtrOp} (LocInfoE loc_193 (!{PtrOp} (LocInfoE loc_194 ("cur")))))) at{struct_tree} "right"))) ;
        locinfo: loc_171 ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        locinfo: loc_204 ;
        Return (LocInfoE loc_205 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_205 (i2v 1 i32))))
      ]> $
      <[ "#8" :=
        locinfo: loc_195 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [insert_rec]. *)
  Definition impl_insert_rec (global_insert_rec global_node : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_291 ;
        if{IntOp i32, None}: LocInfoE loc_291 ((LocInfoE loc_292 (use{PtrOp} (LocInfoE loc_294 (!{PtrOp} (LocInfoE loc_295 ("t")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_296 (NULL)))
        then
        locinfo: loc_232 ;
          Goto "#1"
        else
        locinfo: loc_282 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_232 ;
        LocInfoE loc_234 (!{PtrOp} (LocInfoE loc_235 ("t"))) <-{ PtrOp }
          LocInfoE loc_236 (Call (LocInfoE loc_238 (global_node)) [@{expr} LocInfoE loc_239 (NULL) ;
          LocInfoE loc_240 (use{IntOp i32} (LocInfoE loc_241 ("k"))) ;
          LocInfoE loc_242 (NULL) ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_282 ;
        if{IntOp i32, Some "#3"}: LocInfoE loc_282 ((LocInfoE loc_283 (use{IntOp i32} (LocInfoE loc_284 ((LocInfoE loc_285 (!{PtrOp} (LocInfoE loc_287 (!{PtrOp} (LocInfoE loc_288 ("t")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_289 (use{IntOp i32} (LocInfoE loc_290 ("k")))))
        then
        locinfo: loc_279 ;
          Goto "#6"
        else
        locinfo: loc_270 ;
          Goto "#7"
      ]> $
      <[ "#3" :=
        locinfo: loc_270 ;
        if{IntOp i32, None}: LocInfoE loc_270 ((LocInfoE loc_271 (use{IntOp i32} (LocInfoE loc_272 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_273 (use{IntOp i32} (LocInfoE loc_274 ((LocInfoE loc_275 (!{PtrOp} (LocInfoE loc_277 (!{PtrOp} (LocInfoE loc_278 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_247 ;
          Goto "#4"
        else
        locinfo: loc_259 ;
          Goto "#5"
      ]> $
      <[ "#4" :=
        locinfo: loc_247 ;
        expr: (LocInfoE loc_247 (Call (LocInfoE loc_249 (global_insert_rec)) [@{expr} LocInfoE loc_250 (&(LocInfoE loc_251 ((LocInfoE loc_252 (!{PtrOp} (LocInfoE loc_254 (!{PtrOp} (LocInfoE loc_255 ("t")))))) at{struct_tree} "left"))) ;
        LocInfoE loc_256 (use{IntOp i32} (LocInfoE loc_257 ("k"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#5" :=
        locinfo: loc_259 ;
        expr: (LocInfoE loc_259 (Call (LocInfoE loc_261 (global_insert_rec)) [@{expr} LocInfoE loc_262 (&(LocInfoE loc_263 ((LocInfoE loc_264 (!{PtrOp} (LocInfoE loc_266 (!{PtrOp} (LocInfoE loc_267 ("t")))))) at{struct_tree} "right"))) ;
        LocInfoE loc_268 (use{IntOp i32} (LocInfoE loc_269 ("k"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#6" :=
        locinfo: loc_279 ;
        Return (VOID)
      ]> $
      <[ "#7" :=
        locinfo: loc_270 ;
        Goto "#3"
      ]> $∅
    )%E
  |}.

  (* Definition of function [insert]. *)
  Definition impl_insert (global_node : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
      ("cur", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_360 (&(LocInfoE loc_362 (!{PtrOp} (LocInfoE loc_363 ("t"))))) ;
        locinfo: loc_300 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_354 ;
        if{IntOp i32, None}: LocInfoE loc_354 ((LocInfoE loc_355 (use{PtrOp} (LocInfoE loc_357 (!{PtrOp} (LocInfoE loc_358 ("cur")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_359 (NULL)))
        then
        locinfo: loc_345 ;
          Goto "#2"
        else
        locinfo: loc_301 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_345 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_345 ((LocInfoE loc_346 (use{IntOp i32} (LocInfoE loc_347 ((LocInfoE loc_348 (!{PtrOp} (LocInfoE loc_350 (!{PtrOp} (LocInfoE loc_351 ("cur")))))) at{struct_tree} "key")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_352 (use{IntOp i32} (LocInfoE loc_353 ("k")))))
        then
        locinfo: loc_342 ;
          Goto "#7"
        else
        locinfo: loc_333 ;
          Goto "#8"
      ]> $
      <[ "#3" :=
        locinfo: loc_301 ;
        LocInfoE loc_303 (!{PtrOp} (LocInfoE loc_304 ("cur"))) <-{ PtrOp }
          LocInfoE loc_305 (Call (LocInfoE loc_307 (global_node)) [@{expr} LocInfoE loc_308 (NULL) ;
          LocInfoE loc_309 (use{IntOp i32} (LocInfoE loc_310 ("k"))) ;
          LocInfoE loc_311 (NULL) ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        locinfo: loc_333 ;
        if{IntOp i32, None}: LocInfoE loc_333 ((LocInfoE loc_334 (use{IntOp i32} (LocInfoE loc_335 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_336 (use{IntOp i32} (LocInfoE loc_337 ((LocInfoE loc_338 (!{PtrOp} (LocInfoE loc_340 (!{PtrOp} (LocInfoE loc_341 ("cur")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_316 ;
          Goto "#5"
        else
        locinfo: loc_325 ;
          Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_316 ;
        LocInfoE loc_317 ("cur") <-{ PtrOp }
          LocInfoE loc_318 (&(LocInfoE loc_319 ((LocInfoE loc_320 (!{PtrOp} (LocInfoE loc_322 (!{PtrOp} (LocInfoE loc_323 ("cur")))))) at{struct_tree} "left"))) ;
        locinfo: loc_300 ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        locinfo: loc_325 ;
        LocInfoE loc_326 ("cur") <-{ PtrOp }
          LocInfoE loc_327 (&(LocInfoE loc_328 ((LocInfoE loc_329 (!{PtrOp} (LocInfoE loc_331 (!{PtrOp} (LocInfoE loc_332 ("cur")))))) at{struct_tree} "right"))) ;
        locinfo: loc_300 ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        locinfo: loc_342 ;
        Return (VOID)
      ]> $
      <[ "#8" :=
        locinfo: loc_333 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [tree_max]. *)
  Definition impl_tree_max (global_tree_max : loc): function := {|
    f_args := [
      ("t", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_388 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_388 ((LocInfoE loc_389 (use{PtrOp} (LocInfoE loc_390 ((LocInfoE loc_391 (!{PtrOp} (LocInfoE loc_393 (!{PtrOp} (LocInfoE loc_394 ("t")))))) at{struct_tree} "right")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_395 (NULL)))
        then
        locinfo: loc_380 ;
          Goto "#2"
        else
        locinfo: loc_369 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_369 ;
        Return (LocInfoE loc_370 (Call (LocInfoE loc_372 (global_tree_max)) [@{expr} LocInfoE loc_373 (&(LocInfoE loc_374 ((LocInfoE loc_375 (!{PtrOp} (LocInfoE loc_377 (!{PtrOp} (LocInfoE loc_378 ("t")))))) at{struct_tree} "right"))) ]))
      ]> $
      <[ "#2" :=
        locinfo: loc_380 ;
        Return (LocInfoE loc_381 (use{IntOp i32} (LocInfoE loc_382 ((LocInfoE loc_383 (!{PtrOp} (LocInfoE loc_385 (!{PtrOp} (LocInfoE loc_386 ("t")))))) at{struct_tree} "key"))))
      ]> $
      <[ "#3" :=
        locinfo: loc_369 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [remove]. *)
  Definition impl_remove (global_remove global_tfree global_tree_max : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
      ("m", it_layout i32);
      ("tmp", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_513 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_513 ((LocInfoE loc_514 (use{PtrOp} (LocInfoE loc_516 (!{PtrOp} (LocInfoE loc_517 ("t")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_518 (NULL)))
        then
        locinfo: loc_510 ;
          Goto "#8"
        else
        locinfo: loc_500 ;
          Goto "#9"
      ]> $
      <[ "#1" :=
        locinfo: loc_500 ;
        if{IntOp i32, None}: LocInfoE loc_500 ((LocInfoE loc_501 (use{IntOp i32} (LocInfoE loc_502 ("k")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_503 (use{IntOp i32} (LocInfoE loc_504 ((LocInfoE loc_505 (!{PtrOp} (LocInfoE loc_507 (!{PtrOp} (LocInfoE loc_508 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_458 ;
          Goto "#2"
        else
        locinfo: loc_491 ;
          Goto "#5"
      ]> $
      <[ "#2" :=
        locinfo: loc_458 ;
        if{IntOp i32, None}: LocInfoE loc_458 ((LocInfoE loc_459 (use{PtrOp} (LocInfoE loc_460 ((LocInfoE loc_461 (!{PtrOp} (LocInfoE loc_463 (!{PtrOp} (LocInfoE loc_464 ("t")))))) at{struct_tree} "left")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_465 (NULL)))
        then
        locinfo: loc_405 ;
          Goto "#3"
        else
        locinfo: loc_436 ;
          Goto "#4"
      ]> $
      <[ "#3" :=
        locinfo: loc_405 ;
        LocInfoE loc_425 ("m") <-{ IntOp i32 }
          LocInfoE loc_426 (Call (LocInfoE loc_428 (global_tree_max)) [@{expr} LocInfoE loc_429 (&(LocInfoE loc_430 ((LocInfoE loc_431 (!{PtrOp} (LocInfoE loc_433 (!{PtrOp} (LocInfoE loc_434 ("t")))))) at{struct_tree} "left"))) ]) ;
        locinfo: loc_406 ;
        expr: (LocInfoE loc_406 (Call (LocInfoE loc_416 (global_remove)) [@{expr} LocInfoE loc_417 (&(LocInfoE loc_418 ((LocInfoE loc_419 (!{PtrOp} (LocInfoE loc_421 (!{PtrOp} (LocInfoE loc_422 ("t")))))) at{struct_tree} "left"))) ;
        LocInfoE loc_423 (use{IntOp i32} (LocInfoE loc_424 ("m"))) ])) ;
        locinfo: loc_407 ;
        LocInfoE loc_408 ((LocInfoE loc_409 (!{PtrOp} (LocInfoE loc_411 (!{PtrOp} (LocInfoE loc_412 ("t")))))) at{struct_tree} "key") <-{ IntOp i32 }
          LocInfoE loc_413 (use{IntOp i32} (LocInfoE loc_414 ("m"))) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        locinfo: loc_436 ;
        LocInfoE loc_451 ("tmp") <-{ PtrOp }
          LocInfoE loc_452 (use{PtrOp} (LocInfoE loc_453 ((LocInfoE loc_454 (!{PtrOp} (LocInfoE loc_456 (!{PtrOp} (LocInfoE loc_457 ("t")))))) at{struct_tree} "right"))) ;
        locinfo: loc_437 ;
        expr: (LocInfoE loc_437 (Call (LocInfoE loc_445 (global_tfree)) [@{expr} LocInfoE loc_446 (i2v (layout_of struct_tree).(ly_size) size_t) ;
        LocInfoE loc_447 (use{PtrOp} (LocInfoE loc_449 (!{PtrOp} (LocInfoE loc_450 ("t"))))) ])) ;
        locinfo: loc_438 ;
        LocInfoE loc_440 (!{PtrOp} (LocInfoE loc_441 ("t"))) <-{ PtrOp }
          LocInfoE loc_442 (use{PtrOp} (LocInfoE loc_443 ("tmp"))) ;
        Return (VOID)
      ]> $
      <[ "#5" :=
        locinfo: loc_491 ;
        if{IntOp i32, None}: LocInfoE loc_491 ((LocInfoE loc_492 (use{IntOp i32} (LocInfoE loc_493 ("k")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_494 (use{IntOp i32} (LocInfoE loc_495 ((LocInfoE loc_496 (!{PtrOp} (LocInfoE loc_498 (!{PtrOp} (LocInfoE loc_499 ("t")))))) at{struct_tree} "key")))))
        then
        locinfo: loc_468 ;
          Goto "#6"
        else
        locinfo: loc_480 ;
          Goto "#7"
      ]> $
      <[ "#6" :=
        locinfo: loc_468 ;
        expr: (LocInfoE loc_468 (Call (LocInfoE loc_470 (global_remove)) [@{expr} LocInfoE loc_471 (&(LocInfoE loc_472 ((LocInfoE loc_473 (!{PtrOp} (LocInfoE loc_475 (!{PtrOp} (LocInfoE loc_476 ("t")))))) at{struct_tree} "left"))) ;
        LocInfoE loc_477 (use{IntOp i32} (LocInfoE loc_478 ("k"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#7" :=
        locinfo: loc_480 ;
        expr: (LocInfoE loc_480 (Call (LocInfoE loc_482 (global_remove)) [@{expr} LocInfoE loc_483 (&(LocInfoE loc_484 ((LocInfoE loc_485 (!{PtrOp} (LocInfoE loc_487 (!{PtrOp} (LocInfoE loc_488 ("t")))))) at{struct_tree} "right"))) ;
        LocInfoE loc_489 (use{IntOp i32} (LocInfoE loc_490 ("k"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#8" :=
        locinfo: loc_510 ;
        Return (VOID)
      ]> $
      <[ "#9" :=
        locinfo: loc_500 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [sempty]. *)
  Definition impl_sempty (global_empty : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_521 ;
        Return (LocInfoE loc_522 (Call (LocInfoE loc_524 (global_empty)) [@{expr}  ]))
      ]> $∅
    )%E
  |}.

  (* Definition of function [sinit]. *)
  Definition impl_sinit (global_init : loc): function := {|
    f_args := [
      ("key", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_527 ;
        Return (LocInfoE loc_528 (Call (LocInfoE loc_530 (global_init)) [@{expr} LocInfoE loc_531 (use{IntOp i32} (LocInfoE loc_532 ("key"))) ]))
      ]> $∅
    )%E
  |}.

  (* Definition of function [sfree_tree]. *)
  Definition impl_sfree_tree (global_free_tree : loc): function := {|
    f_args := [
      ("t", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_535 ;
        expr: (LocInfoE loc_535 (Call (LocInfoE loc_537 (global_free_tree)) [@{expr} LocInfoE loc_538 (use{PtrOp} (LocInfoE loc_539 ("t"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [smember]. *)
  Definition impl_smember (global_member : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_542 ;
        Return (LocInfoE loc_543 (Call (LocInfoE loc_545 (global_member)) [@{expr} LocInfoE loc_546 (use{PtrOp} (LocInfoE loc_547 ("t"))) ;
               LocInfoE loc_548 (use{IntOp i32} (LocInfoE loc_549 ("k"))) ]))
      ]> $∅
    )%E
  |}.

  (* Definition of function [sinsert]. *)
  Definition impl_sinsert (global_insert : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_552 ;
        expr: (LocInfoE loc_552 (Call (LocInfoE loc_554 (global_insert)) [@{expr} LocInfoE loc_555 (use{PtrOp} (LocInfoE loc_556 ("t"))) ;
        LocInfoE loc_557 (use{IntOp i32} (LocInfoE loc_558 ("k"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [sremove]. *)
  Definition impl_sremove (global_remove : loc): function := {|
    f_args := [
      ("t", void*);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_561 ;
        expr: (LocInfoE loc_561 (Call (LocInfoE loc_563 (global_remove)) [@{expr} LocInfoE loc_564 (use{PtrOp} (LocInfoE loc_565 ("t"))) ;
        LocInfoE loc_566 (use{IntOp i32} (LocInfoE loc_567 ("k"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [main]. *)
  Definition impl_main (global_sempty global_sfree_tree global_sinit global_sinsert global_smember global_sremove : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("t", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "t" <-{ PtrOp }
          LocInfoE loc_629 (Call (LocInfoE loc_631 (global_sempty)) [@{expr}  ]) ;
        locinfo: loc_571 ;
        LocInfoE loc_624 ("t") <-{ PtrOp }
          LocInfoE loc_625 (Call (LocInfoE loc_627 (global_sinit)) [@{expr} LocInfoE loc_628 (i2v 3 i32) ]) ;
        locinfo: loc_572 ;
        expr: (LocInfoE loc_572 (Call (LocInfoE loc_620 (global_sinsert)) [@{expr} LocInfoE loc_621 (&(LocInfoE loc_622 ("t"))) ;
        LocInfoE loc_623 (i2v 2 i32) ])) ;
        locinfo: loc_573 ;
        assert{BoolOp}: (LocInfoE loc_613 (Call (LocInfoE loc_615 (global_smember)) [@{expr} LocInfoE loc_616 (&(LocInfoE loc_617 ("t"))) ;
        LocInfoE loc_618 (i2v 2 i32) ])) ;
        locinfo: loc_574 ;
        assert{BoolOp}: (LocInfoE loc_607 (Call (LocInfoE loc_609 (global_smember)) [@{expr} LocInfoE loc_610 (&(LocInfoE loc_611 ("t"))) ;
        LocInfoE loc_612 (i2v 3 i32) ])) ;
        locinfo: loc_575 ;
        expr: (LocInfoE loc_575 (Call (LocInfoE loc_603 (global_sremove)) [@{expr} LocInfoE loc_604 (&(LocInfoE loc_605 ("t"))) ;
        LocInfoE loc_606 (i2v 3 i32) ])) ;
        locinfo: loc_576 ;
        expr: (LocInfoE loc_576 (Call (LocInfoE loc_598 (global_sinsert)) [@{expr} LocInfoE loc_599 (&(LocInfoE loc_600 ("t"))) ;
        LocInfoE loc_601 (i2v 3 i32) ])) ;
        locinfo: loc_577 ;
        assert{BoolOp}: (LocInfoE loc_591 (Call (LocInfoE loc_593 (global_smember)) [@{expr} LocInfoE loc_594 (&(LocInfoE loc_595 ("t"))) ;
        LocInfoE loc_596 (i2v 2 i32) ])) ;
        locinfo: loc_578 ;
        expr: (LocInfoE loc_578 (Call (LocInfoE loc_587 (global_sremove)) [@{expr} LocInfoE loc_588 (&(LocInfoE loc_589 ("t"))) ;
        LocInfoE loc_590 (i2v 3 i32) ])) ;
        locinfo: loc_579 ;
        expr: (LocInfoE loc_579 (Call (LocInfoE loc_583 (global_sfree_tree)) [@{expr} LocInfoE loc_584 (&(LocInfoE loc_585 ("t"))) ])) ;
        locinfo: loc_580 ;
        Return (LocInfoE loc_581 (i2v 0 i32))
      ]> $∅
    )%E
  |}.
End code.
