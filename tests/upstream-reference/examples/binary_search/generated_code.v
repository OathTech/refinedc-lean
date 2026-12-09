From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/binary_search.c]. *)
Section code.
  Definition file_0 : string := "include/assume.h".
  Definition file_1 : string := "examples/binary_search.c".
  Definition file_2 : string := "include/refinedc.h".
  Definition file_3 : string := "include/refinedc_malloc.h".
  Definition loc_2 : location_info := LocationInfo file_2 116 2 116 47.
  Definition loc_3 : location_info := LocationInfo file_2 116 9 116 46.
  Definition loc_4 : location_info := LocationInfo file_2 116 9 116 32.
  Definition loc_5 : location_info := LocationInfo file_2 116 33 116 37.
  Definition loc_6 : location_info := LocationInfo file_2 116 33 116 37.
  Definition loc_7 : location_info := LocationInfo file_2 116 39 116 45.
  Definition loc_8 : location_info := LocationInfo file_2 116 39 116 45.
  Definition loc_11 : location_info := LocationInfo file_0 146 2 146 12.
  Definition loc_12 : location_info := LocationInfo file_0 151 2 151 11.
  Definition loc_13 : location_info := LocationInfo file_0 151 9 151 10.
  Definition loc_14 : location_info := LocationInfo file_0 146 10 146 12.
  Definition loc_15 : location_info := LocationInfo file_0 146 8 146 9.
  Definition loc_18 : location_info := LocationInfo file_3 179 2 179 23.
  Definition loc_19 : location_info := LocationInfo file_3 180 2 180 42.
  Definition loc_20 : location_info := LocationInfo file_3 181 2 181 11.
  Definition loc_21 : location_info := LocationInfo file_3 181 9 181 10.
  Definition loc_22 : location_info := LocationInfo file_3 181 9 181 10.
  Definition loc_23 : location_info := LocationInfo file_3 180 26 180 42.
  Definition loc_24 : location_info := LocationInfo file_3 180 28 180 40.
  Definition loc_25 : location_info := LocationInfo file_3 180 28 180 37.
  Definition loc_26 : location_info := LocationInfo file_3 180 28 180 37.
  Definition loc_27 : location_info := LocationInfo file_3 180 2 180 42.
  Definition loc_28 : location_info := LocationInfo file_3 180 5 180 24.
  Definition loc_29 : location_info := LocationInfo file_3 180 5 180 6.
  Definition loc_30 : location_info := LocationInfo file_3 180 5 180 6.
  Definition loc_31 : location_info := LocationInfo file_3 180 10 180 24.
  Definition loc_32 : location_info := LocationInfo file_3 179 12 179 22.
  Definition loc_33 : location_info := LocationInfo file_3 179 12 179 18.
  Definition loc_34 : location_info := LocationInfo file_3 179 12 179 18.
  Definition loc_35 : location_info := LocationInfo file_3 179 19 179 21.
  Definition loc_36 : location_info := LocationInfo file_3 179 19 179 21.
  Definition loc_41 : location_info := LocationInfo file_1 203 2 203 22.
  Definition loc_42 : location_info := LocationInfo file_1 209 2 216 3.
  Definition loc_43 : location_info := LocationInfo file_1 217 2 217 11.
  Definition loc_44 : location_info := LocationInfo file_1 217 9 217 10.
  Definition loc_45 : location_info := LocationInfo file_1 217 9 217 10.
  Definition loc_46 : location_info := LocationInfo file_1 209 15 216 3.
  Definition loc_47 : location_info := LocationInfo file_1 210 4 210 31.
  Definition loc_48 : location_info := LocationInfo file_1 211 4 215 5.
  Definition loc_49 : location_info := LocationInfo file_1 211 24 213 7.
  Definition loc_50 : location_info := LocationInfo file_1 212 6 212 16.
  Definition loc_51 : location_info := LocationInfo file_1 212 6 212 7.
  Definition loc_52 : location_info := LocationInfo file_1 212 10 212 15.
  Definition loc_53 : location_info := LocationInfo file_1 212 10 212 11.
  Definition loc_54 : location_info := LocationInfo file_1 212 10 212 11.
  Definition loc_55 : location_info := LocationInfo file_1 212 14 212 15.
  Definition loc_56 : location_info := LocationInfo file_1 213 13 215 5.
  Definition loc_57 : location_info := LocationInfo file_1 214 6 214 12.
  Definition loc_58 : location_info := LocationInfo file_1 214 6 214 7.
  Definition loc_59 : location_info := LocationInfo file_1 214 10 214 11.
  Definition loc_60 : location_info := LocationInfo file_1 214 10 214 11.
  Definition loc_61 : location_info := LocationInfo file_1 211 8 211 22.
  Definition loc_62 : location_info := LocationInfo file_1 211 8 211 12.
  Definition loc_63 : location_info := LocationInfo file_1 211 8 211 12.
  Definition loc_64 : location_info := LocationInfo file_1 211 8 211 12.
  Definition loc_65 : location_info := LocationInfo file_1 211 13 211 18.
  Definition loc_66 : location_info := LocationInfo file_1 211 13 211 18.
  Definition loc_67 : location_info := LocationInfo file_1 211 13 211 18.
  Definition loc_68 : location_info := LocationInfo file_1 211 13 211 15.
  Definition loc_69 : location_info := LocationInfo file_1 211 13 211 15.
  Definition loc_70 : location_info := LocationInfo file_1 211 16 211 17.
  Definition loc_71 : location_info := LocationInfo file_1 211 16 211 17.
  Definition loc_72 : location_info := LocationInfo file_1 211 20 211 21.
  Definition loc_73 : location_info := LocationInfo file_1 211 20 211 21.
  Definition loc_74 : location_info := LocationInfo file_1 210 15 210 30.
  Definition loc_75 : location_info := LocationInfo file_1 210 15 210 16.
  Definition loc_76 : location_info := LocationInfo file_1 210 15 210 16.
  Definition loc_77 : location_info := LocationInfo file_1 210 19 210 30.
  Definition loc_78 : location_info := LocationInfo file_1 210 19 210 26.
  Definition loc_79 : location_info := LocationInfo file_1 210 20 210 21.
  Definition loc_80 : location_info := LocationInfo file_1 210 20 210 21.
  Definition loc_81 : location_info := LocationInfo file_1 210 24 210 25.
  Definition loc_82 : location_info := LocationInfo file_1 210 24 210 25.
  Definition loc_83 : location_info := LocationInfo file_1 210 29 210 30.
  Definition loc_86 : location_info := LocationInfo file_1 209 8 209 13.
  Definition loc_87 : location_info := LocationInfo file_1 209 8 209 9.
  Definition loc_88 : location_info := LocationInfo file_1 209 8 209 9.
  Definition loc_89 : location_info := LocationInfo file_1 209 12 209 13.
  Definition loc_90 : location_info := LocationInfo file_1 209 12 209 13.
  Definition loc_91 : location_info := LocationInfo file_1 203 20 203 21.
  Definition loc_92 : location_info := LocationInfo file_1 203 20 203 21.
  Definition loc_95 : location_info := LocationInfo file_1 203 13 203 14.
  Definition loc_100 : location_info := LocationInfo file_1 226 2 226 26.
  Definition loc_101 : location_info := LocationInfo file_1 227 2 227 20.
  Definition loc_102 : location_info := LocationInfo file_1 227 9 227 19.
  Definition loc_103 : location_info := LocationInfo file_1 227 9 227 12.
  Definition loc_104 : location_info := LocationInfo file_1 227 9 227 12.
  Definition loc_105 : location_info := LocationInfo file_1 227 10 227 12.
  Definition loc_106 : location_info := LocationInfo file_1 227 10 227 12.
  Definition loc_107 : location_info := LocationInfo file_1 227 16 227 19.
  Definition loc_108 : location_info := LocationInfo file_1 227 16 227 19.
  Definition loc_109 : location_info := LocationInfo file_1 227 17 227 19.
  Definition loc_110 : location_info := LocationInfo file_1 227 17 227 19.
  Definition loc_111 : location_info := LocationInfo file_1 226 24 226 25.
  Definition loc_112 : location_info := LocationInfo file_1 226 24 226 25.
  Definition loc_115 : location_info := LocationInfo file_1 226 15 226 16.
  Definition loc_116 : location_info := LocationInfo file_1 226 15 226 16.
  Definition loc_121 : location_info := LocationInfo file_1 235 2 235 18.
  Definition loc_122 : location_info := LocationInfo file_1 236 2 236 36.
  Definition loc_123 : location_info := LocationInfo file_1 237 2 237 36.
  Definition loc_124 : location_info := LocationInfo file_1 238 2 238 36.
  Definition loc_125 : location_info := LocationInfo file_1 239 2 239 36.
  Definition loc_126 : location_info := LocationInfo file_1 240 2 240 36.
  Definition loc_127 : location_info := LocationInfo file_1 241 2 241 15.
  Definition loc_128 : location_info := LocationInfo file_1 242 2 242 15.
  Definition loc_129 : location_info := LocationInfo file_1 243 2 243 15.
  Definition loc_130 : location_info := LocationInfo file_1 244 2 244 15.
  Definition loc_131 : location_info := LocationInfo file_1 245 2 245 15.
  Definition loc_132 : location_info := LocationInfo file_1 247 2 247 20.
  Definition loc_133 : location_info := LocationInfo file_1 248 2 248 66.
  Definition loc_134 : location_info := LocationInfo file_1 249 2 249 19.
  Definition loc_135 : location_info := LocationInfo file_1 251 2 251 16.
  Definition loc_136 : location_info := LocationInfo file_1 252 2 252 16.
  Definition loc_137 : location_info := LocationInfo file_1 253 2 253 16.
  Definition loc_138 : location_info := LocationInfo file_1 254 2 254 16.
  Definition loc_139 : location_info := LocationInfo file_1 255 2 255 16.
  Definition loc_140 : location_info := LocationInfo file_1 255 2 255 6.
  Definition loc_141 : location_info := LocationInfo file_1 255 2 255 6.
  Definition loc_142 : location_info := LocationInfo file_1 255 7 255 14.
  Definition loc_143 : location_info := LocationInfo file_1 255 7 255 14.
  Definition loc_144 : location_info := LocationInfo file_1 255 7 255 14.
  Definition loc_145 : location_info := LocationInfo file_1 255 7 255 11.
  Definition loc_146 : location_info := LocationInfo file_1 255 7 255 11.
  Definition loc_147 : location_info := LocationInfo file_1 255 12 255 13.
  Definition loc_148 : location_info := LocationInfo file_1 254 2 254 6.
  Definition loc_149 : location_info := LocationInfo file_1 254 2 254 6.
  Definition loc_150 : location_info := LocationInfo file_1 254 7 254 14.
  Definition loc_151 : location_info := LocationInfo file_1 254 7 254 14.
  Definition loc_152 : location_info := LocationInfo file_1 254 7 254 14.
  Definition loc_153 : location_info := LocationInfo file_1 254 7 254 11.
  Definition loc_154 : location_info := LocationInfo file_1 254 7 254 11.
  Definition loc_155 : location_info := LocationInfo file_1 254 12 254 13.
  Definition loc_156 : location_info := LocationInfo file_1 253 2 253 6.
  Definition loc_157 : location_info := LocationInfo file_1 253 2 253 6.
  Definition loc_158 : location_info := LocationInfo file_1 253 7 253 14.
  Definition loc_159 : location_info := LocationInfo file_1 253 7 253 14.
  Definition loc_160 : location_info := LocationInfo file_1 253 7 253 14.
  Definition loc_161 : location_info := LocationInfo file_1 253 7 253 11.
  Definition loc_162 : location_info := LocationInfo file_1 253 7 253 11.
  Definition loc_163 : location_info := LocationInfo file_1 253 12 253 13.
  Definition loc_164 : location_info := LocationInfo file_1 252 2 252 6.
  Definition loc_165 : location_info := LocationInfo file_1 252 2 252 6.
  Definition loc_166 : location_info := LocationInfo file_1 252 7 252 14.
  Definition loc_167 : location_info := LocationInfo file_1 252 7 252 14.
  Definition loc_168 : location_info := LocationInfo file_1 252 7 252 14.
  Definition loc_169 : location_info := LocationInfo file_1 252 7 252 11.
  Definition loc_170 : location_info := LocationInfo file_1 252 7 252 11.
  Definition loc_171 : location_info := LocationInfo file_1 252 12 252 13.
  Definition loc_172 : location_info := LocationInfo file_1 251 2 251 6.
  Definition loc_173 : location_info := LocationInfo file_1 251 2 251 6.
  Definition loc_174 : location_info := LocationInfo file_1 251 7 251 14.
  Definition loc_175 : location_info := LocationInfo file_1 251 7 251 14.
  Definition loc_176 : location_info := LocationInfo file_1 251 7 251 14.
  Definition loc_177 : location_info := LocationInfo file_1 251 7 251 11.
  Definition loc_178 : location_info := LocationInfo file_1 251 7 251 11.
  Definition loc_179 : location_info := LocationInfo file_1 251 12 251 13.
  Definition loc_180 : location_info := LocationInfo file_1 249 9 249 17.
  Definition loc_181 : location_info := LocationInfo file_1 249 9 249 12.
  Definition loc_182 : location_info := LocationInfo file_1 249 9 249 12.
  Definition loc_183 : location_info := LocationInfo file_1 249 16 249 17.
  Definition loc_184 : location_info := LocationInfo file_1 248 12 248 65.
  Definition loc_185 : location_info := LocationInfo file_1 248 12 248 25.
  Definition loc_186 : location_info := LocationInfo file_1 248 12 248 25.
  Definition loc_187 : location_info := LocationInfo file_1 248 26 248 37.
  Definition loc_188 : location_info := LocationInfo file_1 248 39 248 52.
  Definition loc_189 : location_info := LocationInfo file_1 248 48 248 52.
  Definition loc_190 : location_info := LocationInfo file_1 248 48 248 52.
  Definition loc_191 : location_info := LocationInfo file_1 248 54 248 55.
  Definition loc_192 : location_info := LocationInfo file_1 248 57 248 64.
  Definition loc_193 : location_info := LocationInfo file_1 248 58 248 64.
  Definition loc_196 : location_info := LocationInfo file_1 247 18 247 19.
  Definition loc_199 : location_info := LocationInfo file_1 245 2 245 10.
  Definition loc_200 : location_info := LocationInfo file_1 245 3 245 10.
  Definition loc_201 : location_info := LocationInfo file_1 245 3 245 10.
  Definition loc_202 : location_info := LocationInfo file_1 245 3 245 10.
  Definition loc_203 : location_info := LocationInfo file_1 245 3 245 7.
  Definition loc_204 : location_info := LocationInfo file_1 245 3 245 7.
  Definition loc_205 : location_info := LocationInfo file_1 245 8 245 9.
  Definition loc_206 : location_info := LocationInfo file_1 245 13 245 14.
  Definition loc_207 : location_info := LocationInfo file_1 244 2 244 10.
  Definition loc_208 : location_info := LocationInfo file_1 244 3 244 10.
  Definition loc_209 : location_info := LocationInfo file_1 244 3 244 10.
  Definition loc_210 : location_info := LocationInfo file_1 244 3 244 10.
  Definition loc_211 : location_info := LocationInfo file_1 244 3 244 7.
  Definition loc_212 : location_info := LocationInfo file_1 244 3 244 7.
  Definition loc_213 : location_info := LocationInfo file_1 244 8 244 9.
  Definition loc_214 : location_info := LocationInfo file_1 244 13 244 14.
  Definition loc_215 : location_info := LocationInfo file_1 243 2 243 10.
  Definition loc_216 : location_info := LocationInfo file_1 243 3 243 10.
  Definition loc_217 : location_info := LocationInfo file_1 243 3 243 10.
  Definition loc_218 : location_info := LocationInfo file_1 243 3 243 10.
  Definition loc_219 : location_info := LocationInfo file_1 243 3 243 7.
  Definition loc_220 : location_info := LocationInfo file_1 243 3 243 7.
  Definition loc_221 : location_info := LocationInfo file_1 243 8 243 9.
  Definition loc_222 : location_info := LocationInfo file_1 243 13 243 14.
  Definition loc_223 : location_info := LocationInfo file_1 242 2 242 10.
  Definition loc_224 : location_info := LocationInfo file_1 242 3 242 10.
  Definition loc_225 : location_info := LocationInfo file_1 242 3 242 10.
  Definition loc_226 : location_info := LocationInfo file_1 242 3 242 10.
  Definition loc_227 : location_info := LocationInfo file_1 242 3 242 7.
  Definition loc_228 : location_info := LocationInfo file_1 242 3 242 7.
  Definition loc_229 : location_info := LocationInfo file_1 242 8 242 9.
  Definition loc_230 : location_info := LocationInfo file_1 242 13 242 14.
  Definition loc_231 : location_info := LocationInfo file_1 241 2 241 10.
  Definition loc_232 : location_info := LocationInfo file_1 241 3 241 10.
  Definition loc_233 : location_info := LocationInfo file_1 241 3 241 10.
  Definition loc_234 : location_info := LocationInfo file_1 241 3 241 10.
  Definition loc_235 : location_info := LocationInfo file_1 241 3 241 7.
  Definition loc_236 : location_info := LocationInfo file_1 241 3 241 7.
  Definition loc_237 : location_info := LocationInfo file_1 241 8 241 9.
  Definition loc_238 : location_info := LocationInfo file_1 241 13 241 14.
  Definition loc_239 : location_info := LocationInfo file_1 240 2 240 9.
  Definition loc_240 : location_info := LocationInfo file_1 240 2 240 9.
  Definition loc_241 : location_info := LocationInfo file_1 240 2 240 6.
  Definition loc_242 : location_info := LocationInfo file_1 240 2 240 6.
  Definition loc_243 : location_info := LocationInfo file_1 240 7 240 8.
  Definition loc_244 : location_info := LocationInfo file_1 240 12 240 35.
  Definition loc_245 : location_info := LocationInfo file_1 240 12 240 19.
  Definition loc_246 : location_info := LocationInfo file_1 240 12 240 19.
  Definition loc_247 : location_info := LocationInfo file_1 240 20 240 34.
  Definition loc_248 : location_info := LocationInfo file_1 239 2 239 9.
  Definition loc_249 : location_info := LocationInfo file_1 239 2 239 9.
  Definition loc_250 : location_info := LocationInfo file_1 239 2 239 6.
  Definition loc_251 : location_info := LocationInfo file_1 239 2 239 6.
  Definition loc_252 : location_info := LocationInfo file_1 239 7 239 8.
  Definition loc_253 : location_info := LocationInfo file_1 239 12 239 35.
  Definition loc_254 : location_info := LocationInfo file_1 239 12 239 19.
  Definition loc_255 : location_info := LocationInfo file_1 239 12 239 19.
  Definition loc_256 : location_info := LocationInfo file_1 239 20 239 34.
  Definition loc_257 : location_info := LocationInfo file_1 238 2 238 9.
  Definition loc_258 : location_info := LocationInfo file_1 238 2 238 9.
  Definition loc_259 : location_info := LocationInfo file_1 238 2 238 6.
  Definition loc_260 : location_info := LocationInfo file_1 238 2 238 6.
  Definition loc_261 : location_info := LocationInfo file_1 238 7 238 8.
  Definition loc_262 : location_info := LocationInfo file_1 238 12 238 35.
  Definition loc_263 : location_info := LocationInfo file_1 238 12 238 19.
  Definition loc_264 : location_info := LocationInfo file_1 238 12 238 19.
  Definition loc_265 : location_info := LocationInfo file_1 238 20 238 34.
  Definition loc_266 : location_info := LocationInfo file_1 237 2 237 9.
  Definition loc_267 : location_info := LocationInfo file_1 237 2 237 9.
  Definition loc_268 : location_info := LocationInfo file_1 237 2 237 6.
  Definition loc_269 : location_info := LocationInfo file_1 237 2 237 6.
  Definition loc_270 : location_info := LocationInfo file_1 237 7 237 8.
  Definition loc_271 : location_info := LocationInfo file_1 237 12 237 35.
  Definition loc_272 : location_info := LocationInfo file_1 237 12 237 19.
  Definition loc_273 : location_info := LocationInfo file_1 237 12 237 19.
  Definition loc_274 : location_info := LocationInfo file_1 237 20 237 34.
  Definition loc_275 : location_info := LocationInfo file_1 236 2 236 9.
  Definition loc_276 : location_info := LocationInfo file_1 236 2 236 9.
  Definition loc_277 : location_info := LocationInfo file_1 236 2 236 6.
  Definition loc_278 : location_info := LocationInfo file_1 236 2 236 6.
  Definition loc_279 : location_info := LocationInfo file_1 236 7 236 8.
  Definition loc_280 : location_info := LocationInfo file_1 236 12 236 35.
  Definition loc_281 : location_info := LocationInfo file_1 236 12 236 19.
  Definition loc_282 : location_info := LocationInfo file_1 236 12 236 19.
  Definition loc_283 : location_info := LocationInfo file_1 236 20 236 34.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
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

  (* Definition of function [xmalloc]. *)
  Definition impl_xmalloc (global_malloc global_safe_exit : loc): function := {|
    f_args := [
      ("sz", it_layout size_t)
    ];
    f_local_vars := [
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "p" <-{ PtrOp }
          LocInfoE loc_32 (Call (LocInfoE loc_34 (global_malloc)) [@{expr} LocInfoE loc_35 (use{IntOp size_t} (LocInfoE loc_36 ("sz"))) ]) ;
        locinfo: loc_28 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_28 ((LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_31 (NULL)))
        then
        locinfo: loc_24 ;
          Goto "#2"
        else
        locinfo: loc_20 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_20 ;
        Return (LocInfoE loc_21 (use{PtrOp} (LocInfoE loc_22 ("p"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_24 ;
        expr: (LocInfoE loc_24 (Call (LocInfoE loc_26 (global_safe_exit)) [@{expr}  ])) ;
        locinfo: loc_20 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_20 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [binary_search]. *)
  Definition impl_binary_search : function := {|
    f_args := [
      ("comp", void*);
      ("xs", void*);
      ("n", it_layout size_t);
      ("x", void*)
    ];
    f_local_vars := [
      ("r", it_layout size_t);
      ("l", it_layout size_t);
      ("k", it_layout size_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "l" <-{ IntOp size_t }
          LocInfoE loc_95 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_95 (i2v 0 i32))) ;
        "r" <-{ IntOp size_t }
          LocInfoE loc_91 (use{IntOp size_t} (LocInfoE loc_92 ("n"))) ;
        locinfo: loc_42 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_86 ;
        if{IntOp i32, None}: LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp size_t} (LocInfoE loc_88 ("l")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_89 (use{IntOp size_t} (LocInfoE loc_90 ("r")))))
        then
        Goto "#2"
        else
        locinfo: loc_43 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        "k" <-{ IntOp size_t }
          LocInfoE loc_74 ((LocInfoE loc_75 (use{IntOp size_t} (LocInfoE loc_76 ("l")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_77 ((LocInfoE loc_78 ((LocInfoE loc_79 (use{IntOp size_t} (LocInfoE loc_80 ("r")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_81 (use{IntOp size_t} (LocInfoE loc_82 ("l")))))) /{IntOp size_t, IntOp size_t} (LocInfoE loc_83 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_83 (i2v 2 i32))))))) ;
        locinfo: loc_61 ;
        if{BoolOp, None}: LocInfoE loc_61 (Call (LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("comp")))) [@{expr} LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_67 ((LocInfoE loc_68 (!{PtrOp} (LocInfoE loc_69 ("xs")))) at_offset{void*, PtrOp, IntOp size_t} (LocInfoE loc_70 (use{IntOp size_t} (LocInfoE loc_71 ("k"))))))) ;
                          LocInfoE loc_72 (use{PtrOp} (LocInfoE loc_73 ("x"))) ])
        then
        locinfo: loc_50 ;
          Goto "#4"
        else
        locinfo: loc_57 ;
          Goto "#5"
      ]> $
      <[ "#3" :=
        locinfo: loc_43 ;
        Return (LocInfoE loc_44 (use{IntOp size_t} (LocInfoE loc_45 ("l"))))
      ]> $
      <[ "#4" :=
        locinfo: loc_50 ;
        LocInfoE loc_51 ("l") <-{ IntOp size_t }
          LocInfoE loc_52 ((LocInfoE loc_53 (use{IntOp size_t} (LocInfoE loc_54 ("k")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_55 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_55 (i2v 1 i32))))) ;
        locinfo: loc_42 ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        locinfo: loc_57 ;
        LocInfoE loc_58 ("r") <-{ IntOp size_t }
          LocInfoE loc_59 (use{IntOp size_t} (LocInfoE loc_60 ("k"))) ;
        locinfo: loc_42 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [compare_int]. *)
  Definition impl_compare_int : function := {|
    f_args := [
      ("x", void*);
      ("y", void*)
    ];
    f_local_vars := [
      ("xi", void*);
      ("yi", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "xi" <-{ PtrOp }
          LocInfoE loc_115 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ("x"))))) ;
        "yi" <-{ PtrOp }
          LocInfoE loc_111 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_111 (use{PtrOp} (LocInfoE loc_112 ("y"))))) ;
        locinfo: loc_101 ;
        Return (LocInfoE loc_102 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_102 ((LocInfoE loc_103 (use{IntOp size_t} (LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("xi")))))) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_107 (use{IntOp size_t} (LocInfoE loc_109 (!{PtrOp} (LocInfoE loc_110 ("yi"))))))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [test]. *)
  Definition impl_test (global_binary_search global_compare_int global_free global_xmalloc : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("res", it_layout i32);
      ("ptrs", mk_array_layout void* 5);
      ("needle", it_layout size_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_122 ;
        LocInfoE loc_276 ((LocInfoE loc_278 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_279 (i2v 0 i32))) <-{ PtrOp }
          LocInfoE loc_280 (Call (LocInfoE loc_282 (global_xmalloc)) [@{expr} LocInfoE loc_283 (i2v (it_layout size_t).(ly_size) size_t) ]) ;
        locinfo: loc_123 ;
        LocInfoE loc_267 ((LocInfoE loc_269 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_270 (i2v 1 i32))) <-{ PtrOp }
          LocInfoE loc_271 (Call (LocInfoE loc_273 (global_xmalloc)) [@{expr} LocInfoE loc_274 (i2v (it_layout size_t).(ly_size) size_t) ]) ;
        locinfo: loc_124 ;
        LocInfoE loc_258 ((LocInfoE loc_260 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_261 (i2v 2 i32))) <-{ PtrOp }
          LocInfoE loc_262 (Call (LocInfoE loc_264 (global_xmalloc)) [@{expr} LocInfoE loc_265 (i2v (it_layout size_t).(ly_size) size_t) ]) ;
        locinfo: loc_125 ;
        LocInfoE loc_249 ((LocInfoE loc_251 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_252 (i2v 3 i32))) <-{ PtrOp }
          LocInfoE loc_253 (Call (LocInfoE loc_255 (global_xmalloc)) [@{expr} LocInfoE loc_256 (i2v (it_layout size_t).(ly_size) size_t) ]) ;
        locinfo: loc_126 ;
        LocInfoE loc_240 ((LocInfoE loc_242 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_243 (i2v 4 i32))) <-{ PtrOp }
          LocInfoE loc_244 (Call (LocInfoE loc_246 (global_xmalloc)) [@{expr} LocInfoE loc_247 (i2v (it_layout size_t).(ly_size) size_t) ]) ;
        locinfo: loc_127 ;
        LocInfoE loc_232 (!{PtrOp} (LocInfoE loc_234 ((LocInfoE loc_236 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_237 (i2v 0 i32))))) <-{ IntOp size_t }
          LocInfoE loc_238 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_238 (i2v 0 i32))) ;
        locinfo: loc_128 ;
        LocInfoE loc_224 (!{PtrOp} (LocInfoE loc_226 ((LocInfoE loc_228 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_229 (i2v 1 i32))))) <-{ IntOp size_t }
          LocInfoE loc_230 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_230 (i2v 1 i32))) ;
        locinfo: loc_129 ;
        LocInfoE loc_216 (!{PtrOp} (LocInfoE loc_218 ((LocInfoE loc_220 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_221 (i2v 2 i32))))) <-{ IntOp size_t }
          LocInfoE loc_222 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_222 (i2v 2 i32))) ;
        locinfo: loc_130 ;
        LocInfoE loc_208 (!{PtrOp} (LocInfoE loc_210 ((LocInfoE loc_212 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_213 (i2v 3 i32))))) <-{ IntOp size_t }
          LocInfoE loc_214 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_214 (i2v 3 i32))) ;
        locinfo: loc_131 ;
        LocInfoE loc_200 (!{PtrOp} (LocInfoE loc_202 ((LocInfoE loc_204 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_205 (i2v 4 i32))))) <-{ IntOp size_t }
          LocInfoE loc_206 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_206 (i2v 4 i32))) ;
        "needle" <-{ IntOp size_t }
          LocInfoE loc_196 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_196 (i2v 2 i32))) ;
        "res" <-{ IntOp i32 }
          LocInfoE loc_184 (UnOp (CastOp $ IntOp i32) (IntOp size_t) (LocInfoE loc_184 (Call (LocInfoE loc_186 (global_binary_search)) [@{expr} LocInfoE loc_187 (global_compare_int) ;
          LocInfoE loc_188 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_189 (&(LocInfoE loc_190 ("ptrs"))))) ;
          LocInfoE loc_191 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_191 (i2v 5 i32))) ;
          LocInfoE loc_192 (&(LocInfoE loc_193 ("needle"))) ]))) ;
        locinfo: loc_134 ;
        assert{IntOp i32}: (LocInfoE loc_180 ((LocInfoE loc_181 (use{IntOp i32} (LocInfoE loc_182 ("res")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_183 (i2v 3 i32)))) ;
        locinfo: loc_135 ;
        expr: (LocInfoE loc_135 (Call (LocInfoE loc_173 (global_free)) [@{expr} LocInfoE loc_174 (use{PtrOp} (LocInfoE loc_176 ((LocInfoE loc_178 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_179 (i2v 0 i32))))) ])) ;
        locinfo: loc_136 ;
        expr: (LocInfoE loc_136 (Call (LocInfoE loc_165 (global_free)) [@{expr} LocInfoE loc_166 (use{PtrOp} (LocInfoE loc_168 ((LocInfoE loc_170 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_171 (i2v 1 i32))))) ])) ;
        locinfo: loc_137 ;
        expr: (LocInfoE loc_137 (Call (LocInfoE loc_157 (global_free)) [@{expr} LocInfoE loc_158 (use{PtrOp} (LocInfoE loc_160 ((LocInfoE loc_162 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_163 (i2v 2 i32))))) ])) ;
        locinfo: loc_138 ;
        expr: (LocInfoE loc_138 (Call (LocInfoE loc_149 (global_free)) [@{expr} LocInfoE loc_150 (use{PtrOp} (LocInfoE loc_152 ((LocInfoE loc_154 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_155 (i2v 3 i32))))) ])) ;
        locinfo: loc_139 ;
        expr: (LocInfoE loc_139 (Call (LocInfoE loc_141 (global_free)) [@{expr} LocInfoE loc_142 (use{PtrOp} (LocInfoE loc_144 ((LocInfoE loc_146 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_147 (i2v 4 i32))))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
