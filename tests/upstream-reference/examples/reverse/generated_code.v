From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/reverse.c]. *)
Section code.
  Definition file_0 : string := "examples/reverse.c".
  Definition file_1 : string := "include/refinedc.h".
  Definition loc_2 : location_info := LocationInfo file_1 89 2 89 47.
  Definition loc_3 : location_info := LocationInfo file_1 89 9 89 46.
  Definition loc_4 : location_info := LocationInfo file_1 89 9 89 32.
  Definition loc_5 : location_info := LocationInfo file_1 89 33 89 37.
  Definition loc_6 : location_info := LocationInfo file_1 89 33 89 37.
  Definition loc_7 : location_info := LocationInfo file_1 89 39 89 45.
  Definition loc_8 : location_info := LocationInfo file_1 89 39 89 45.
  Definition loc_11 : location_info := LocationInfo file_0 135 4 135 26.
  Definition loc_12 : location_info := LocationInfo file_0 135 11 135 25.
  Definition loc_15 : location_info := LocationInfo file_0 142 4 142 19.
  Definition loc_16 : location_info := LocationInfo file_0 143 4 143 19.
  Definition loc_17 : location_info := LocationInfo file_0 144 4 144 16.
  Definition loc_18 : location_info := LocationInfo file_0 144 11 144 15.
  Definition loc_19 : location_info := LocationInfo file_0 144 11 144 15.
  Definition loc_20 : location_info := LocationInfo file_0 143 4 143 14.
  Definition loc_21 : location_info := LocationInfo file_0 143 4 143 8.
  Definition loc_22 : location_info := LocationInfo file_0 143 4 143 8.
  Definition loc_23 : location_info := LocationInfo file_0 143 17 143 18.
  Definition loc_24 : location_info := LocationInfo file_0 143 17 143 18.
  Definition loc_25 : location_info := LocationInfo file_0 142 4 142 14.
  Definition loc_26 : location_info := LocationInfo file_0 142 4 142 8.
  Definition loc_27 : location_info := LocationInfo file_0 142 4 142 8.
  Definition loc_28 : location_info := LocationInfo file_0 142 17 142 18.
  Definition loc_29 : location_info := LocationInfo file_0 142 17 142 18.
  Definition loc_32 : location_info := LocationInfo file_0 152 2 154 3.
  Definition loc_33 : location_info := LocationInfo file_0 155 2 155 25.
  Definition loc_34 : location_info := LocationInfo file_0 156 2 156 18.
  Definition loc_35 : location_info := LocationInfo file_0 157 2 157 13.
  Definition loc_36 : location_info := LocationInfo file_0 157 9 157 12.
  Definition loc_37 : location_info := LocationInfo file_0 157 9 157 12.
  Definition loc_38 : location_info := LocationInfo file_0 156 2 156 4.
  Definition loc_39 : location_info := LocationInfo file_0 156 3 156 4.
  Definition loc_40 : location_info := LocationInfo file_0 156 3 156 4.
  Definition loc_41 : location_info := LocationInfo file_0 156 7 156 17.
  Definition loc_42 : location_info := LocationInfo file_0 156 7 156 17.
  Definition loc_43 : location_info := LocationInfo file_0 156 7 156 11.
  Definition loc_44 : location_info := LocationInfo file_0 156 7 156 11.
  Definition loc_45 : location_info := LocationInfo file_0 156 9 156 10.
  Definition loc_46 : location_info := LocationInfo file_0 156 9 156 10.
  Definition loc_47 : location_info := LocationInfo file_0 155 14 155 24.
  Definition loc_48 : location_info := LocationInfo file_0 155 14 155 24.
  Definition loc_49 : location_info := LocationInfo file_0 155 14 155 18.
  Definition loc_50 : location_info := LocationInfo file_0 155 14 155 18.
  Definition loc_51 : location_info := LocationInfo file_0 155 16 155 17.
  Definition loc_52 : location_info := LocationInfo file_0 155 16 155 17.
  Definition loc_55 : location_info := LocationInfo file_0 152 28 154 3.
  Definition loc_56 : location_info := LocationInfo file_0 153 6 153 28.
  Definition loc_57 : location_info := LocationInfo file_0 153 13 153 27.
  Definition loc_58 : location_info := LocationInfo file_0 152 2 154 3.
  Definition loc_59 : location_info := LocationInfo file_0 152 6 152 26.
  Definition loc_60 : location_info := LocationInfo file_0 152 6 152 8.
  Definition loc_61 : location_info := LocationInfo file_0 152 6 152 8.
  Definition loc_62 : location_info := LocationInfo file_0 152 7 152 8.
  Definition loc_63 : location_info := LocationInfo file_0 152 7 152 8.
  Definition loc_64 : location_info := LocationInfo file_0 152 12 152 26.
  Definition loc_67 : location_info := LocationInfo file_0 167 2 169 3.
  Definition loc_68 : location_info := LocationInfo file_0 170 2 170 28.
  Definition loc_69 : location_info := LocationInfo file_0 171 2 173 3.
  Definition loc_70 : location_info := LocationInfo file_0 174 2 174 36.
  Definition loc_71 : location_info := LocationInfo file_0 174 9 174 35.
  Definition loc_72 : location_info := LocationInfo file_0 174 9 174 19.
  Definition loc_73 : location_info := LocationInfo file_0 174 9 174 19.
  Definition loc_74 : location_info := LocationInfo file_0 174 20 174 31.
  Definition loc_75 : location_info := LocationInfo file_0 174 21 174 31.
  Definition loc_76 : location_info := LocationInfo file_0 174 21 174 25.
  Definition loc_77 : location_info := LocationInfo file_0 174 21 174 25.
  Definition loc_78 : location_info := LocationInfo file_0 174 23 174 24.
  Definition loc_79 : location_info := LocationInfo file_0 174 23 174 24.
  Definition loc_80 : location_info := LocationInfo file_0 174 33 174 34.
  Definition loc_81 : location_info := LocationInfo file_0 174 33 174 34.
  Definition loc_82 : location_info := LocationInfo file_0 171 18 173 3.
  Definition loc_83 : location_info := LocationInfo file_0 172 6 172 15.
  Definition loc_84 : location_info := LocationInfo file_0 172 13 172 14.
  Definition loc_85 : location_info := LocationInfo file_0 171 2 173 3.
  Definition loc_86 : location_info := LocationInfo file_0 171 6 171 16.
  Definition loc_87 : location_info := LocationInfo file_0 171 6 171 11.
  Definition loc_88 : location_info := LocationInfo file_0 171 6 171 11.
  Definition loc_89 : location_info := LocationInfo file_0 171 7 171 11.
  Definition loc_90 : location_info := LocationInfo file_0 171 7 171 11.
  Definition loc_91 : location_info := LocationInfo file_0 171 15 171 16.
  Definition loc_92 : location_info := LocationInfo file_0 171 15 171 16.
  Definition loc_93 : location_info := LocationInfo file_0 170 17 170 27.
  Definition loc_94 : location_info := LocationInfo file_0 170 17 170 27.
  Definition loc_95 : location_info := LocationInfo file_0 170 17 170 21.
  Definition loc_96 : location_info := LocationInfo file_0 170 17 170 21.
  Definition loc_97 : location_info := LocationInfo file_0 170 19 170 20.
  Definition loc_98 : location_info := LocationInfo file_0 170 19 170 20.
  Definition loc_101 : location_info := LocationInfo file_0 167 28 169 3.
  Definition loc_102 : location_info := LocationInfo file_0 168 6 168 15.
  Definition loc_103 : location_info := LocationInfo file_0 168 13 168 14.
  Definition loc_104 : location_info := LocationInfo file_0 167 2 169 3.
  Definition loc_105 : location_info := LocationInfo file_0 167 6 167 26.
  Definition loc_106 : location_info := LocationInfo file_0 167 6 167 8.
  Definition loc_107 : location_info := LocationInfo file_0 167 6 167 8.
  Definition loc_108 : location_info := LocationInfo file_0 167 7 167 8.
  Definition loc_109 : location_info := LocationInfo file_0 167 7 167 8.
  Definition loc_110 : location_info := LocationInfo file_0 167 12 167 26.
  Definition loc_113 : location_info := LocationInfo file_0 184 4 184 23.
  Definition loc_114 : location_info := LocationInfo file_0 190 4 199 5.
  Definition loc_115 : location_info := LocationInfo file_0 200 4 200 13.
  Definition loc_116 : location_info := LocationInfo file_0 200 11 200 12.
  Definition loc_117 : location_info := LocationInfo file_0 190 35 199 5.
  Definition loc_118 : location_info := LocationInfo file_0 191 8 191 27.
  Definition loc_119 : location_info := LocationInfo file_0 193 8 193 33.
  Definition loc_120 : location_info := LocationInfo file_0 194 8 196 9.
  Definition loc_121 : location_info := LocationInfo file_0 198 8 198 26.
  Definition loc_122 : location_info := LocationInfo file_0 198 8 198 12.
  Definition loc_123 : location_info := LocationInfo file_0 198 15 198 25.
  Definition loc_124 : location_info := LocationInfo file_0 198 16 198 25.
  Definition loc_125 : location_info := LocationInfo file_0 198 16 198 19.
  Definition loc_126 : location_info := LocationInfo file_0 198 16 198 19.
  Definition loc_127 : location_info := LocationInfo file_0 194 23 196 9.
  Definition loc_128 : location_info := LocationInfo file_0 195 12 195 21.
  Definition loc_129 : location_info := LocationInfo file_0 195 19 195 20.
  Definition loc_130 : location_info := LocationInfo file_0 194 8 196 9.
  Definition loc_131 : location_info := LocationInfo file_0 194 11 194 21.
  Definition loc_132 : location_info := LocationInfo file_0 194 11 194 16.
  Definition loc_133 : location_info := LocationInfo file_0 194 11 194 16.
  Definition loc_134 : location_info := LocationInfo file_0 194 12 194 16.
  Definition loc_135 : location_info := LocationInfo file_0 194 12 194 16.
  Definition loc_136 : location_info := LocationInfo file_0 194 20 194 21.
  Definition loc_137 : location_info := LocationInfo file_0 194 20 194 21.
  Definition loc_138 : location_info := LocationInfo file_0 193 23 193 32.
  Definition loc_139 : location_info := LocationInfo file_0 193 23 193 32.
  Definition loc_140 : location_info := LocationInfo file_0 193 23 193 26.
  Definition loc_141 : location_info := LocationInfo file_0 193 23 193 26.
  Definition loc_144 : location_info := LocationInfo file_0 191 21 191 26.
  Definition loc_145 : location_info := LocationInfo file_0 191 21 191 26.
  Definition loc_146 : location_info := LocationInfo file_0 191 22 191 26.
  Definition loc_147 : location_info := LocationInfo file_0 191 22 191 26.
  Definition loc_150 : location_info := LocationInfo file_0 190 10 190 33.
  Definition loc_151 : location_info := LocationInfo file_0 190 10 190 15.
  Definition loc_152 : location_info := LocationInfo file_0 190 10 190 15.
  Definition loc_153 : location_info := LocationInfo file_0 190 11 190 15.
  Definition loc_154 : location_info := LocationInfo file_0 190 11 190 15.
  Definition loc_155 : location_info := LocationInfo file_0 190 19 190 33.
  Definition loc_156 : location_info := LocationInfo file_0 184 19 184 22.
  Definition loc_157 : location_info := LocationInfo file_0 184 20 184 22.
  Definition loc_158 : location_info := LocationInfo file_0 184 21 184 22.
  Definition loc_159 : location_info := LocationInfo file_0 184 21 184 22.
  Definition loc_164 : location_info := LocationInfo file_0 205 4 205 41.
  Definition loc_165 : location_info := LocationInfo file_0 206 4 206 17.
  Definition loc_166 : location_info := LocationInfo file_0 206 18 206 34.
  Definition loc_167 : location_info := LocationInfo file_0 206 35 206 47.
  Definition loc_168 : location_info := LocationInfo file_0 207 4 207 25.
  Definition loc_169 : location_info := LocationInfo file_0 208 4 208 19.
  Definition loc_170 : location_info := LocationInfo file_0 209 4 209 45.
  Definition loc_171 : location_info := LocationInfo file_0 210 4 210 19.
  Definition loc_172 : location_info := LocationInfo file_0 211 4 211 45.
  Definition loc_173 : location_info := LocationInfo file_0 212 4 212 24.
  Definition loc_174 : location_info := LocationInfo file_0 213 4 213 28.
  Definition loc_175 : location_info := LocationInfo file_0 214 4 214 25.
  Definition loc_176 : location_info := LocationInfo file_0 218 4 218 13.
  Definition loc_177 : location_info := LocationInfo file_0 218 12 218 13.
  Definition loc_178 : location_info := LocationInfo file_0 218 10 218 11.
  Definition loc_179 : location_info := LocationInfo file_0 214 11 214 23.
  Definition loc_180 : location_info := LocationInfo file_0 214 11 214 18.
  Definition loc_181 : location_info := LocationInfo file_0 214 11 214 18.
  Definition loc_182 : location_info := LocationInfo file_0 214 12 214 18.
  Definition loc_183 : location_info := LocationInfo file_0 214 12 214 18.
  Definition loc_184 : location_info := LocationInfo file_0 214 22 214 23.
  Definition loc_185 : location_info := LocationInfo file_0 213 4 213 10.
  Definition loc_186 : location_info := LocationInfo file_0 213 13 213 27.
  Definition loc_187 : location_info := LocationInfo file_0 213 13 213 16.
  Definition loc_188 : location_info := LocationInfo file_0 213 13 213 16.
  Definition loc_189 : location_info := LocationInfo file_0 213 17 213 26.
  Definition loc_190 : location_info := LocationInfo file_0 213 18 213 26.
  Definition loc_191 : location_info := LocationInfo file_0 213 19 213 26.
  Definition loc_192 : location_info := LocationInfo file_0 213 19 213 26.
  Definition loc_193 : location_info := LocationInfo file_0 213 20 213 26.
  Definition loc_194 : location_info := LocationInfo file_0 213 20 213 26.
  Definition loc_195 : location_info := LocationInfo file_0 212 4 212 10.
  Definition loc_196 : location_info := LocationInfo file_0 212 13 212 23.
  Definition loc_197 : location_info := LocationInfo file_0 212 13 212 16.
  Definition loc_198 : location_info := LocationInfo file_0 212 13 212 16.
  Definition loc_199 : location_info := LocationInfo file_0 212 17 212 22.
  Definition loc_200 : location_info := LocationInfo file_0 212 18 212 22.
  Definition loc_201 : location_info := LocationInfo file_0 211 4 211 8.
  Definition loc_202 : location_info := LocationInfo file_0 211 11 211 44.
  Definition loc_203 : location_info := LocationInfo file_0 211 11 211 15.
  Definition loc_204 : location_info := LocationInfo file_0 211 11 211 15.
  Definition loc_205 : location_info := LocationInfo file_0 211 16 211 20.
  Definition loc_206 : location_info := LocationInfo file_0 211 16 211 20.
  Definition loc_207 : location_info := LocationInfo file_0 211 22 211 29.
  Definition loc_208 : location_info := LocationInfo file_0 211 23 211 29.
  Definition loc_209 : location_info := LocationInfo file_0 211 31 211 43.
  Definition loc_210 : location_info := LocationInfo file_0 211 32 211 43.
  Definition loc_211 : location_info := LocationInfo file_0 210 4 210 10.
  Definition loc_212 : location_info := LocationInfo file_0 210 13 210 18.
  Definition loc_213 : location_info := LocationInfo file_0 210 14 210 18.
  Definition loc_214 : location_info := LocationInfo file_0 209 4 209 8.
  Definition loc_215 : location_info := LocationInfo file_0 209 11 209 44.
  Definition loc_216 : location_info := LocationInfo file_0 209 11 209 15.
  Definition loc_217 : location_info := LocationInfo file_0 209 11 209 15.
  Definition loc_218 : location_info := LocationInfo file_0 209 16 209 20.
  Definition loc_219 : location_info := LocationInfo file_0 209 16 209 20.
  Definition loc_220 : location_info := LocationInfo file_0 209 22 209 29.
  Definition loc_221 : location_info := LocationInfo file_0 209 23 209 29.
  Definition loc_222 : location_info := LocationInfo file_0 209 31 209 43.
  Definition loc_223 : location_info := LocationInfo file_0 209 32 209 43.
  Definition loc_224 : location_info := LocationInfo file_0 208 17 208 18.
  Definition loc_227 : location_info := LocationInfo file_0 207 18 207 24.
  Definition loc_228 : location_info := LocationInfo file_0 207 18 207 22.
  Definition loc_229 : location_info := LocationInfo file_0 207 18 207 22.
  Definition loc_234 : location_info := LocationInfo file_0 226 2 226 25.
  Definition loc_235 : location_info := LocationInfo file_0 227 2 227 21.
  Definition loc_236 : location_info := LocationInfo file_0 228 2 228 8.
  Definition loc_237 : location_info := LocationInfo file_0 232 2 237 3.
  Definition loc_238 : location_info := LocationInfo file_0 238 2 238 11.
  Definition loc_239 : location_info := LocationInfo file_0 238 9 238 10.
  Definition loc_240 : location_info := LocationInfo file_0 238 9 238 10.
  Definition loc_241 : location_info := LocationInfo file_0 232 30 237 3.
  Definition loc_242 : location_info := LocationInfo file_0 233 4 233 16.
  Definition loc_243 : location_info := LocationInfo file_0 234 4 234 16.
  Definition loc_244 : location_info := LocationInfo file_0 235 4 235 10.
  Definition loc_245 : location_info := LocationInfo file_0 236 4 236 10.
  Definition loc_246 : location_info := LocationInfo file_0 236 4 236 5.
  Definition loc_247 : location_info := LocationInfo file_0 236 8 236 9.
  Definition loc_248 : location_info := LocationInfo file_0 236 8 236 9.
  Definition loc_249 : location_info := LocationInfo file_0 235 4 235 5.
  Definition loc_250 : location_info := LocationInfo file_0 235 8 235 9.
  Definition loc_251 : location_info := LocationInfo file_0 235 8 235 9.
  Definition loc_252 : location_info := LocationInfo file_0 234 4 234 11.
  Definition loc_253 : location_info := LocationInfo file_0 234 4 234 5.
  Definition loc_254 : location_info := LocationInfo file_0 234 4 234 5.
  Definition loc_255 : location_info := LocationInfo file_0 234 14 234 15.
  Definition loc_256 : location_info := LocationInfo file_0 234 14 234 15.
  Definition loc_257 : location_info := LocationInfo file_0 233 4 233 5.
  Definition loc_258 : location_info := LocationInfo file_0 233 8 233 15.
  Definition loc_259 : location_info := LocationInfo file_0 233 8 233 15.
  Definition loc_260 : location_info := LocationInfo file_0 233 8 233 9.
  Definition loc_261 : location_info := LocationInfo file_0 233 8 233 9.
  Definition loc_262 : location_info := LocationInfo file_0 232 9 232 28.
  Definition loc_263 : location_info := LocationInfo file_0 232 9 232 10.
  Definition loc_264 : location_info := LocationInfo file_0 232 9 232 10.
  Definition loc_265 : location_info := LocationInfo file_0 232 14 232 28.
  Definition loc_266 : location_info := LocationInfo file_0 228 2 228 3.
  Definition loc_267 : location_info := LocationInfo file_0 228 6 228 7.
  Definition loc_268 : location_info := LocationInfo file_0 228 6 228 7.
  Definition loc_269 : location_info := LocationInfo file_0 227 2 227 3.
  Definition loc_270 : location_info := LocationInfo file_0 227 6 227 20.
  Definition loc_273 : location_info := LocationInfo file_0 246 2 246 26.
  Definition loc_274 : location_info := LocationInfo file_0 251 2 255 3.
  Definition loc_275 : location_info := LocationInfo file_0 256 2 256 11.
  Definition loc_276 : location_info := LocationInfo file_0 256 9 256 10.
  Definition loc_277 : location_info := LocationInfo file_0 256 9 256 10.
  Definition loc_278 : location_info := LocationInfo file_0 251 34 255 3.
  Definition loc_279 : location_info := LocationInfo file_0 252 6 252 31.
  Definition loc_280 : location_info := LocationInfo file_0 254 6 254 24.
  Definition loc_281 : location_info := LocationInfo file_0 254 6 254 10.
  Definition loc_282 : location_info := LocationInfo file_0 254 13 254 23.
  Definition loc_283 : location_info := LocationInfo file_0 254 14 254 23.
  Definition loc_284 : location_info := LocationInfo file_0 254 14 254 17.
  Definition loc_285 : location_info := LocationInfo file_0 254 14 254 17.
  Definition loc_286 : location_info := LocationInfo file_0 252 25 252 30.
  Definition loc_287 : location_info := LocationInfo file_0 252 25 252 30.
  Definition loc_288 : location_info := LocationInfo file_0 252 26 252 30.
  Definition loc_289 : location_info := LocationInfo file_0 252 26 252 30.
  Definition loc_292 : location_info := LocationInfo file_0 251 9 251 32.
  Definition loc_293 : location_info := LocationInfo file_0 251 9 251 14.
  Definition loc_294 : location_info := LocationInfo file_0 251 9 251 14.
  Definition loc_295 : location_info := LocationInfo file_0 251 10 251 14.
  Definition loc_296 : location_info := LocationInfo file_0 251 10 251 14.
  Definition loc_297 : location_info := LocationInfo file_0 251 18 251 32.
  Definition loc_298 : location_info := LocationInfo file_0 246 23 246 25.
  Definition loc_299 : location_info := LocationInfo file_0 246 24 246 25.

  (* Definition of struct [__cerbty_unnamed_tag_520]. *)
  Program Definition struct___cerbty_unnamed_tag_520 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [list]. *)
  Program Definition struct_list := {|
    sl_members := [
      (Some "head", void*);
      (Some "tail", void*)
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

  (* Definition of function [init]. *)
  Definition impl_init : function := {|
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

  (* Definition of function [push]. *)
  Definition impl_push : function := {|
    f_args := [
      ("p", void*);
      ("e", void*);
      ("node", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_15 ;
        LocInfoE loc_25 ((LocInfoE loc_26 (!{PtrOp} (LocInfoE loc_27 ("node")))) at{struct_list} "head") <-{ PtrOp }
          LocInfoE loc_28 (use{PtrOp} (LocInfoE loc_29 ("e"))) ;
        locinfo: loc_16 ;
        LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("node")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_23 (use{PtrOp} (LocInfoE loc_24 ("p"))) ;
        locinfo: loc_17 ;
        Return (LocInfoE loc_18 (use{PtrOp} (LocInfoE loc_19 ("node"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [pop]. *)
  Definition impl_pop : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("ret", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_59 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_59 ((LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_62 (!{PtrOp} (LocInfoE loc_63 ("p")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_64 (NULL)))
        then
        locinfo: loc_56 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "ret" <-{ PtrOp }
          LocInfoE loc_47 (use{PtrOp} (LocInfoE loc_48 ((LocInfoE loc_49 (!{PtrOp} (LocInfoE loc_51 (!{PtrOp} (LocInfoE loc_52 ("p")))))) at{struct_list} "head"))) ;
        locinfo: loc_34 ;
        LocInfoE loc_39 (!{PtrOp} (LocInfoE loc_40 ("p"))) <-{ PtrOp }
          LocInfoE loc_41 (use{PtrOp} (LocInfoE loc_42 ((LocInfoE loc_43 (!{PtrOp} (LocInfoE loc_45 (!{PtrOp} (LocInfoE loc_46 ("p")))))) at{struct_list} "tail"))) ;
        locinfo: loc_35 ;
        Return (LocInfoE loc_36 (use{PtrOp} (LocInfoE loc_37 ("ret"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_56 ;
        Return (LocInfoE loc_57 (NULL))
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [member_rec]. *)
  Definition impl_member_rec (global_member_rec : loc): function := {|
    f_args := [
      ("p", void*);
      ("k", it_layout size_t)
    ];
    f_local_vars := [
      ("head", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_105 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_105 ((LocInfoE loc_106 (use{PtrOp} (LocInfoE loc_108 (!{PtrOp} (LocInfoE loc_109 ("p")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_110 (NULL)))
        then
        locinfo: loc_102 ;
          Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#1" :=
        "head" <-{ PtrOp }
          LocInfoE loc_93 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_93 (use{PtrOp} (LocInfoE loc_94 ((LocInfoE loc_95 (!{PtrOp} (LocInfoE loc_97 (!{PtrOp} (LocInfoE loc_98 ("p")))))) at{struct_list} "head"))))) ;
        locinfo: loc_86 ;
        if{IntOp i32, Some "#2"}: LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp size_t} (LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("head")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_91 (use{IntOp size_t} (LocInfoE loc_92 ("k")))))
        then
        locinfo: loc_83 ;
          Goto "#3"
        else
        locinfo: loc_70 ;
          Goto "#4"
      ]> $
      <[ "#2" :=
        locinfo: loc_70 ;
        Return (LocInfoE loc_71 (Call (LocInfoE loc_73 (global_member_rec)) [@{expr} LocInfoE loc_74 (&(LocInfoE loc_75 ((LocInfoE loc_76 (!{PtrOp} (LocInfoE loc_78 (!{PtrOp} (LocInfoE loc_79 ("p")))))) at{struct_list} "tail"))) ;
               LocInfoE loc_80 (use{IntOp size_t} (LocInfoE loc_81 ("k"))) ]))
      ]> $
      <[ "#3" :=
        locinfo: loc_83 ;
        Return (LocInfoE loc_84 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_84 (i2v 1 i32))))
      ]> $
      <[ "#4" :=
        locinfo: loc_70 ;
        Goto "#2"
      ]> $
      <[ "#5" :=
        locinfo: loc_102 ;
        Return (LocInfoE loc_103 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_103 (i2v 0 i32))))
      ]> $
      <[ "#6" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [member]. *)
  Definition impl_member : function := {|
    f_args := [
      ("p", void*);
      ("k", it_layout size_t)
    ];
    f_local_vars := [
      ("prev", void*);
      ("cur", void*);
      ("head", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "prev" <-{ PtrOp }
          LocInfoE loc_156 (&(LocInfoE loc_158 (!{PtrOp} (LocInfoE loc_159 ("p"))))) ;
        locinfo: loc_114 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_150 ;
        if{IntOp i32, None}: LocInfoE loc_150 ((LocInfoE loc_151 (use{PtrOp} (LocInfoE loc_153 (!{PtrOp} (LocInfoE loc_154 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_155 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_115 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_144 (use{PtrOp} (LocInfoE loc_146 (!{PtrOp} (LocInfoE loc_147 ("prev"))))) ;
        "head" <-{ PtrOp }
          LocInfoE loc_138 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_138 (use{PtrOp} (LocInfoE loc_139 ((LocInfoE loc_140 (!{PtrOp} (LocInfoE loc_141 ("cur")))) at{struct_list} "head"))))) ;
        locinfo: loc_131 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_131 ((LocInfoE loc_132 (use{IntOp size_t} (LocInfoE loc_134 (!{PtrOp} (LocInfoE loc_135 ("head")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_136 (use{IntOp size_t} (LocInfoE loc_137 ("k")))))
        then
        locinfo: loc_128 ;
          Goto "#5"
        else
        locinfo: loc_121 ;
          Goto "#6"
      ]> $
      <[ "#3" :=
        locinfo: loc_115 ;
        Return (LocInfoE loc_116 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_116 (i2v 0 i32))))
      ]> $
      <[ "#4" :=
        locinfo: loc_121 ;
        LocInfoE loc_122 ("prev") <-{ PtrOp }
          LocInfoE loc_123 (&(LocInfoE loc_124 ((LocInfoE loc_125 (!{PtrOp} (LocInfoE loc_126 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_114 ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        locinfo: loc_128 ;
        Return (LocInfoE loc_129 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_129 (i2v 1 i32))))
      ]> $
      <[ "#6" :=
        locinfo: loc_121 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [test]. *)
  Definition impl_test (global_init global_pop global_push : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("list", void*);
      ("local1", it_layout i32);
      ("local1_node", layout_of struct_list);
      ("local3", void*);
      ("local2", void*);
      ("local4", void*);
      ("local2_node", layout_of struct_list)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "list" <-{ PtrOp }
          LocInfoE loc_227 (Call (LocInfoE loc_229 (global_init)) [@{expr}  ]) ;
        "local1" <-{ IntOp i32 } LocInfoE loc_224 (i2v 0 i32) ;
        locinfo: loc_170 ;
        LocInfoE loc_214 ("list") <-{ PtrOp }
          LocInfoE loc_215 (Call (LocInfoE loc_217 (global_push)) [@{expr} LocInfoE loc_218 (use{PtrOp} (LocInfoE loc_219 ("list"))) ;
          LocInfoE loc_220 (&(LocInfoE loc_221 ("local1"))) ;
          LocInfoE loc_222 (&(LocInfoE loc_223 ("local1_node"))) ]) ;
        locinfo: loc_171 ;
        LocInfoE loc_211 ("local2") <-{ PtrOp }
          LocInfoE loc_212 (&(LocInfoE loc_213 ("list"))) ;
        locinfo: loc_172 ;
        LocInfoE loc_201 ("list") <-{ PtrOp }
          LocInfoE loc_202 (Call (LocInfoE loc_204 (global_push)) [@{expr} LocInfoE loc_205 (use{PtrOp} (LocInfoE loc_206 ("list"))) ;
          LocInfoE loc_207 (&(LocInfoE loc_208 ("local2"))) ;
          LocInfoE loc_209 (&(LocInfoE loc_210 ("local2_node"))) ]) ;
        locinfo: loc_173 ;
        LocInfoE loc_195 ("local3") <-{ PtrOp }
          LocInfoE loc_196 (Call (LocInfoE loc_198 (global_pop)) [@{expr} LocInfoE loc_199 (&(LocInfoE loc_200 ("list"))) ]) ;
        locinfo: loc_174 ;
        LocInfoE loc_185 ("local4") <-{ PtrOp }
          LocInfoE loc_186 (Call (LocInfoE loc_188 (global_pop)) [@{expr} LocInfoE loc_189 (&(LocInfoE loc_191 (!{PtrOp} (LocInfoE loc_193 (!{PtrOp} (LocInfoE loc_194 ("local3"))))))) ]) ;
        locinfo: loc_175 ;
        assert{IntOp i32}: (LocInfoE loc_179 ((LocInfoE loc_180 (use{IntOp i32} (LocInfoE loc_182 (!{PtrOp} (LocInfoE loc_183 ("local4")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_184 (i2v 0 i32)))) ;
        locinfo: loc_176 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_178 ;
        if{IntOp i32, None}: LocInfoE loc_178 (i2v 1 i32)
        then
        locinfo: loc_176 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_176 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [reverse]. *)
  Definition impl_reverse : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("v", void*);
      ("w", void*);
      ("t", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_235 ;
        LocInfoE loc_269 ("w") <-{ PtrOp } LocInfoE loc_270 (NULL) ;
        locinfo: loc_236 ;
        LocInfoE loc_266 ("v") <-{ PtrOp }
          LocInfoE loc_267 (use{PtrOp} (LocInfoE loc_268 ("p"))) ;
        locinfo: loc_237 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_262 ;
        if{IntOp i32, None}: LocInfoE loc_262 ((LocInfoE loc_263 (use{PtrOp} (LocInfoE loc_264 ("v")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_265 (NULL)))
        then
        locinfo: loc_242 ;
          Goto "#2"
        else
        locinfo: loc_238 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_242 ;
        LocInfoE loc_257 ("t") <-{ PtrOp }
          LocInfoE loc_258 (use{PtrOp} (LocInfoE loc_259 ((LocInfoE loc_260 (!{PtrOp} (LocInfoE loc_261 ("v")))) at{struct_list} "tail"))) ;
        locinfo: loc_243 ;
        LocInfoE loc_252 ((LocInfoE loc_253 (!{PtrOp} (LocInfoE loc_254 ("v")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_255 (use{PtrOp} (LocInfoE loc_256 ("w"))) ;
        locinfo: loc_244 ;
        LocInfoE loc_249 ("w") <-{ PtrOp }
          LocInfoE loc_250 (use{PtrOp} (LocInfoE loc_251 ("v"))) ;
        locinfo: loc_245 ;
        LocInfoE loc_246 ("v") <-{ PtrOp }
          LocInfoE loc_247 (use{PtrOp} (LocInfoE loc_248 ("t"))) ;
        locinfo: loc_237 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_238 ;
        Return (LocInfoE loc_239 (use{PtrOp} (LocInfoE loc_240 ("w"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [forward]. *)
  Definition impl_forward : function := {|
    f_args := [
      ("p", void*)
    ];
    f_local_vars := [
      ("prev", void*);
      ("cur", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "prev" <-{ PtrOp } LocInfoE loc_298 (&(LocInfoE loc_299 ("p"))) ;
        locinfo: loc_274 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_292 ;
        if{IntOp i32, None}: LocInfoE loc_292 ((LocInfoE loc_293 (use{PtrOp} (LocInfoE loc_295 (!{PtrOp} (LocInfoE loc_296 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_297 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_275 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_286 (use{PtrOp} (LocInfoE loc_288 (!{PtrOp} (LocInfoE loc_289 ("prev"))))) ;
        locinfo: loc_280 ;
        LocInfoE loc_281 ("prev") <-{ PtrOp }
          LocInfoE loc_282 (&(LocInfoE loc_283 ((LocInfoE loc_284 (!{PtrOp} (LocInfoE loc_285 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_274 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_275 ;
        Return (LocInfoE loc_276 (use{PtrOp} (LocInfoE loc_277 ("p"))))
      ]> $∅
    )%E
  |}.
End code.
