import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.t03_list.generated_code
/- Generated from [src/t03_list.c]. -/
section code
  def file_0 : String := "src/t03_list.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 35 4 35 26
  def loc_12 : location_info := LocationInfo file_0 35 11 35 25
  def loc_15 : location_info := LocationInfo file_0 43 4 43 32
  def loc_16 : location_info := LocationInfo file_0 43 11 43 31
  def loc_17 : location_info := LocationInfo file_0 43 11 43 13
  def loc_18 : location_info := LocationInfo file_0 43 11 43 13
  def loc_19 : location_info := LocationInfo file_0 43 12 43 13
  def loc_20 : location_info := LocationInfo file_0 43 12 43 13
  def loc_21 : location_info := LocationInfo file_0 43 17 43 31
  def loc_24 : location_info := LocationInfo file_0 51 4 51 52
  def loc_25 : location_info := LocationInfo file_0 52 4 52 19
  def loc_26 : location_info := LocationInfo file_0 53 4 53 19
  def loc_27 : location_info := LocationInfo file_0 54 4 54 16
  def loc_28 : location_info := LocationInfo file_0 54 11 54 15
  def loc_29 : location_info := LocationInfo file_0 54 11 54 15
  def loc_30 : location_info := LocationInfo file_0 53 4 53 14
  def loc_31 : location_info := LocationInfo file_0 53 4 53 8
  def loc_32 : location_info := LocationInfo file_0 53 4 53 8
  def loc_33 : location_info := LocationInfo file_0 53 17 53 18
  def loc_34 : location_info := LocationInfo file_0 53 17 53 18
  def loc_35 : location_info := LocationInfo file_0 52 4 52 14
  def loc_36 : location_info := LocationInfo file_0 52 4 52 8
  def loc_37 : location_info := LocationInfo file_0 52 4 52 8
  def loc_38 : location_info := LocationInfo file_0 52 17 52 18
  def loc_39 : location_info := LocationInfo file_0 52 17 52 18
  def loc_40 : location_info := LocationInfo file_0 51 24 51 51
  def loc_41 : location_info := LocationInfo file_0 51 24 51 30
  def loc_42 : location_info := LocationInfo file_0 51 24 51 30
  def loc_43 : location_info := LocationInfo file_0 51 31 51 50
  def loc_48 : location_info := LocationInfo file_0 63 2 65 3
  def loc_49 : location_info := LocationInfo file_0 66 2 66 25
  def loc_50 : location_info := LocationInfo file_0 67 2 67 25
  def loc_51 : location_info := LocationInfo file_0 68 2 68 18
  def loc_52 : location_info := LocationInfo file_0 69 2 69 35
  def loc_53 : location_info := LocationInfo file_0 70 2 70 13
  def loc_54 : location_info := LocationInfo file_0 70 9 70 12
  def loc_55 : location_info := LocationInfo file_0 70 9 70 12
  def loc_56 : location_info := LocationInfo file_0 69 2 69 7
  def loc_57 : location_info := LocationInfo file_0 69 2 69 7
  def loc_58 : location_info := LocationInfo file_0 69 8 69 27
  def loc_59 : location_info := LocationInfo file_0 69 29 69 33
  def loc_60 : location_info := LocationInfo file_0 69 29 69 33
  def loc_61 : location_info := LocationInfo file_0 68 2 68 4
  def loc_62 : location_info := LocationInfo file_0 68 3 68 4
  def loc_63 : location_info := LocationInfo file_0 68 3 68 4
  def loc_64 : location_info := LocationInfo file_0 68 7 68 17
  def loc_65 : location_info := LocationInfo file_0 68 7 68 17
  def loc_66 : location_info := LocationInfo file_0 68 7 68 11
  def loc_67 : location_info := LocationInfo file_0 68 7 68 11
  def loc_68 : location_info := LocationInfo file_0 67 14 67 24
  def loc_69 : location_info := LocationInfo file_0 67 14 67 24
  def loc_70 : location_info := LocationInfo file_0 67 14 67 18
  def loc_71 : location_info := LocationInfo file_0 67 14 67 18
  def loc_74 : location_info := LocationInfo file_0 66 22 66 24
  def loc_75 : location_info := LocationInfo file_0 66 22 66 24
  def loc_76 : location_info := LocationInfo file_0 66 23 66 24
  def loc_77 : location_info := LocationInfo file_0 66 23 66 24
  def loc_80 : location_info := LocationInfo file_0 63 28 65 3
  def loc_81 : location_info := LocationInfo file_0 64 6 64 28
  def loc_82 : location_info := LocationInfo file_0 64 13 64 27
  def loc_83 : location_info := LocationInfo file_0 63 2 65 3
  def loc_84 : location_info := LocationInfo file_0 63 6 63 26
  def loc_85 : location_info := LocationInfo file_0 63 6 63 8
  def loc_86 : location_info := LocationInfo file_0 63 6 63 8
  def loc_87 : location_info := LocationInfo file_0 63 7 63 8
  def loc_88 : location_info := LocationInfo file_0 63 7 63 8
  def loc_89 : location_info := LocationInfo file_0 63 12 63 26
  def loc_92 : location_info := LocationInfo file_0 77 4 77 16
  def loc_93 : location_info := LocationInfo file_0 78 4 78 23
  def loc_94 : location_info := LocationInfo file_0 82 4 87 5
  def loc_95 : location_info := LocationInfo file_0 88 4 88 13
  def loc_96 : location_info := LocationInfo file_0 88 11 88 12
  def loc_97 : location_info := LocationInfo file_0 88 11 88 12
  def loc_98 : location_info := LocationInfo file_0 82 32 87 5
  def loc_99 : location_info := LocationInfo file_0 83 8 83 20
  def loc_100 : location_info := LocationInfo file_0 84 8 84 20
  def loc_101 : location_info := LocationInfo file_0 85 8 85 14
  def loc_102 : location_info := LocationInfo file_0 86 8 86 14
  def loc_103 : location_info := LocationInfo file_0 86 8 86 9
  def loc_104 : location_info := LocationInfo file_0 86 12 86 13
  def loc_105 : location_info := LocationInfo file_0 86 12 86 13
  def loc_106 : location_info := LocationInfo file_0 85 8 85 9
  def loc_107 : location_info := LocationInfo file_0 85 12 85 13
  def loc_108 : location_info := LocationInfo file_0 85 12 85 13
  def loc_109 : location_info := LocationInfo file_0 84 8 84 15
  def loc_110 : location_info := LocationInfo file_0 84 8 84 9
  def loc_111 : location_info := LocationInfo file_0 84 8 84 9
  def loc_112 : location_info := LocationInfo file_0 84 18 84 19
  def loc_113 : location_info := LocationInfo file_0 84 18 84 19
  def loc_114 : location_info := LocationInfo file_0 83 8 83 9
  def loc_115 : location_info := LocationInfo file_0 83 12 83 19
  def loc_116 : location_info := LocationInfo file_0 83 12 83 19
  def loc_117 : location_info := LocationInfo file_0 83 12 83 13
  def loc_118 : location_info := LocationInfo file_0 83 12 83 13
  def loc_119 : location_info := LocationInfo file_0 82 11 82 30
  def loc_120 : location_info := LocationInfo file_0 82 11 82 12
  def loc_121 : location_info := LocationInfo file_0 82 11 82 12
  def loc_122 : location_info := LocationInfo file_0 82 16 82 30
  def loc_123 : location_info := LocationInfo file_0 78 4 78 5
  def loc_124 : location_info := LocationInfo file_0 78 8 78 22
  def loc_127 : location_info := LocationInfo file_0 97 2 97 17
  def loc_128 : location_info := LocationInfo file_0 101 2 104 3
  def loc_129 : location_info := LocationInfo file_0 105 2 105 13
  def loc_130 : location_info := LocationInfo file_0 105 9 105 12
  def loc_131 : location_info := LocationInfo file_0 105 9 105 12
  def loc_132 : location_info := LocationInfo file_0 101 31 104 3
  def loc_133 : location_info := LocationInfo file_0 102 4 102 20
  def loc_134 : location_info := LocationInfo file_0 103 4 103 13
  def loc_135 : location_info := LocationInfo file_0 103 4 103 7
  def loc_136 : location_info := LocationInfo file_0 103 4 103 13
  def loc_137 : location_info := LocationInfo file_0 103 4 103 13
  def loc_138 : location_info := LocationInfo file_0 103 4 103 7
  def loc_139 : location_info := LocationInfo file_0 103 11 103 12
  def loc_140 : location_info := LocationInfo file_0 102 4 102 5
  def loc_141 : location_info := LocationInfo file_0 102 8 102 19
  def loc_142 : location_info := LocationInfo file_0 102 9 102 19
  def loc_143 : location_info := LocationInfo file_0 102 9 102 13
  def loc_144 : location_info := LocationInfo file_0 102 9 102 13
  def loc_145 : location_info := LocationInfo file_0 102 11 102 12
  def loc_146 : location_info := LocationInfo file_0 102 11 102 12
  def loc_147 : location_info := LocationInfo file_0 101 9 101 29
  def loc_148 : location_info := LocationInfo file_0 101 9 101 11
  def loc_149 : location_info := LocationInfo file_0 101 9 101 11
  def loc_150 : location_info := LocationInfo file_0 101 10 101 11
  def loc_151 : location_info := LocationInfo file_0 101 10 101 11
  def loc_152 : location_info := LocationInfo file_0 101 15 101 29
  def loc_153 : location_info := LocationInfo file_0 97 15 97 16
  def loc_158 : location_info := LocationInfo file_0 114 2 116 3
  def loc_159 : location_info := LocationInfo file_0 117 2 117 37
  def loc_160 : location_info := LocationInfo file_0 117 9 117 36
  def loc_161 : location_info := LocationInfo file_0 117 9 117 32
  def loc_162 : location_info := LocationInfo file_0 117 9 117 23
  def loc_163 : location_info := LocationInfo file_0 117 9 117 23
  def loc_164 : location_info := LocationInfo file_0 117 24 117 31
  def loc_165 : location_info := LocationInfo file_0 117 24 117 31
  def loc_166 : location_info := LocationInfo file_0 117 24 117 25
  def loc_167 : location_info := LocationInfo file_0 117 24 117 25
  def loc_168 : location_info := LocationInfo file_0 117 35 117 36
  def loc_169 : location_info := LocationInfo file_0 114 26 116 3
  def loc_170 : location_info := LocationInfo file_0 115 4 115 13
  def loc_171 : location_info := LocationInfo file_0 115 11 115 12
  def loc_172 : location_info := LocationInfo file_0 114 2 116 3
  def loc_173 : location_info := LocationInfo file_0 114 5 114 24
  def loc_174 : location_info := LocationInfo file_0 114 5 114 6
  def loc_175 : location_info := LocationInfo file_0 114 5 114 6
  def loc_176 : location_info := LocationInfo file_0 114 10 114 24
  def loc_179 : location_info := LocationInfo file_0 126 2 126 17
  def loc_180 : location_info := LocationInfo file_0 130 2 133 3
  def loc_181 : location_info := LocationInfo file_0 134 2 134 13
  def loc_182 : location_info := LocationInfo file_0 134 9 134 12
  def loc_183 : location_info := LocationInfo file_0 134 9 134 12
  def loc_184 : location_info := LocationInfo file_0 130 30 133 3
  def loc_185 : location_info := LocationInfo file_0 131 4 131 16
  def loc_186 : location_info := LocationInfo file_0 132 4 132 13
  def loc_187 : location_info := LocationInfo file_0 132 4 132 7
  def loc_188 : location_info := LocationInfo file_0 132 4 132 13
  def loc_189 : location_info := LocationInfo file_0 132 4 132 13
  def loc_190 : location_info := LocationInfo file_0 132 4 132 7
  def loc_191 : location_info := LocationInfo file_0 132 11 132 12
  def loc_192 : location_info := LocationInfo file_0 131 4 131 5
  def loc_193 : location_info := LocationInfo file_0 131 8 131 15
  def loc_194 : location_info := LocationInfo file_0 131 8 131 15
  def loc_195 : location_info := LocationInfo file_0 131 8 131 9
  def loc_196 : location_info := LocationInfo file_0 131 8 131 9
  def loc_197 : location_info := LocationInfo file_0 130 9 130 28
  def loc_198 : location_info := LocationInfo file_0 130 9 130 10
  def loc_199 : location_info := LocationInfo file_0 130 9 130 10
  def loc_200 : location_info := LocationInfo file_0 130 14 130 28
  def loc_201 : location_info := LocationInfo file_0 126 15 126 16
  def loc_206 : location_info := LocationInfo file_0 141 2 141 19
  def loc_207 : location_info := LocationInfo file_0 145 2 147 3
  def loc_208 : location_info := LocationInfo file_0 148 2 148 12
  def loc_209 : location_info := LocationInfo file_0 148 2 148 6
  def loc_210 : location_info := LocationInfo file_0 148 3 148 6
  def loc_211 : location_info := LocationInfo file_0 148 3 148 6
  def loc_212 : location_info := LocationInfo file_0 148 9 148 11
  def loc_213 : location_info := LocationInfo file_0 148 9 148 11
  def loc_214 : location_info := LocationInfo file_0 145 31 147 3
  def loc_215 : location_info := LocationInfo file_0 146 4 146 26
  def loc_216 : location_info := LocationInfo file_0 146 4 146 7
  def loc_217 : location_info := LocationInfo file_0 146 10 146 25
  def loc_218 : location_info := LocationInfo file_0 146 11 146 25
  def loc_219 : location_info := LocationInfo file_0 146 12 146 18
  def loc_220 : location_info := LocationInfo file_0 146 12 146 18
  def loc_221 : location_info := LocationInfo file_0 146 14 146 17
  def loc_222 : location_info := LocationInfo file_0 146 14 146 17
  def loc_223 : location_info := LocationInfo file_0 145 8 145 30
  def loc_224 : location_info := LocationInfo file_0 145 8 145 12
  def loc_225 : location_info := LocationInfo file_0 145 8 145 12
  def loc_226 : location_info := LocationInfo file_0 145 9 145 12
  def loc_227 : location_info := LocationInfo file_0 145 9 145 12
  def loc_228 : location_info := LocationInfo file_0 145 16 145 30
  def loc_229 : location_info := LocationInfo file_0 141 16 141 18
  def loc_230 : location_info := LocationInfo file_0 141 16 141 18
  def loc_235 : location_info := LocationInfo file_0 158 4 158 21
  def loc_236 : location_info := LocationInfo file_0 163 4 172 5
  def loc_237 : location_info := LocationInfo file_0 173 4 173 13
  def loc_238 : location_info := LocationInfo file_0 173 11 173 12
  def loc_239 : location_info := LocationInfo file_0 163 35 172 5
  def loc_240 : location_info := LocationInfo file_0 164 8 164 27
  def loc_241 : location_info := LocationInfo file_0 166 8 166 33
  def loc_242 : location_info := LocationInfo file_0 167 8 169 9
  def loc_243 : location_info := LocationInfo file_0 171 8 171 26
  def loc_244 : location_info := LocationInfo file_0 171 8 171 12
  def loc_245 : location_info := LocationInfo file_0 171 15 171 25
  def loc_246 : location_info := LocationInfo file_0 171 16 171 25
  def loc_247 : location_info := LocationInfo file_0 171 16 171 19
  def loc_248 : location_info := LocationInfo file_0 171 16 171 19
  def loc_249 : location_info := LocationInfo file_0 167 23 169 9
  def loc_250 : location_info := LocationInfo file_0 168 12 168 21
  def loc_251 : location_info := LocationInfo file_0 168 19 168 20
  def loc_252 : location_info := LocationInfo file_0 167 8 169 9
  def loc_253 : location_info := LocationInfo file_0 167 11 167 21
  def loc_254 : location_info := LocationInfo file_0 167 11 167 16
  def loc_255 : location_info := LocationInfo file_0 167 11 167 16
  def loc_256 : location_info := LocationInfo file_0 167 12 167 16
  def loc_257 : location_info := LocationInfo file_0 167 12 167 16
  def loc_258 : location_info := LocationInfo file_0 167 20 167 21
  def loc_259 : location_info := LocationInfo file_0 167 20 167 21
  def loc_260 : location_info := LocationInfo file_0 166 23 166 32
  def loc_261 : location_info := LocationInfo file_0 166 23 166 32
  def loc_262 : location_info := LocationInfo file_0 166 23 166 26
  def loc_263 : location_info := LocationInfo file_0 166 23 166 26
  def loc_266 : location_info := LocationInfo file_0 164 21 164 26
  def loc_267 : location_info := LocationInfo file_0 164 21 164 26
  def loc_268 : location_info := LocationInfo file_0 164 22 164 26
  def loc_269 : location_info := LocationInfo file_0 164 22 164 26
  def loc_272 : location_info := LocationInfo file_0 163 10 163 33
  def loc_273 : location_info := LocationInfo file_0 163 10 163 15
  def loc_274 : location_info := LocationInfo file_0 163 10 163 15
  def loc_275 : location_info := LocationInfo file_0 163 11 163 15
  def loc_276 : location_info := LocationInfo file_0 163 11 163 15
  def loc_277 : location_info := LocationInfo file_0 163 19 163 33
  def loc_278 : location_info := LocationInfo file_0 158 19 158 20
  def loc_279 : location_info := LocationInfo file_0 158 19 158 20
  def loc_284 : location_info := LocationInfo file_0 180 2 180 18
  def loc_285 : location_info := LocationInfo file_0 181 2 181 18
  def loc_286 : location_info := LocationInfo file_0 190 2 195 3
  def loc_287 : location_info := LocationInfo file_0 190 31 195 3
  def loc_288 : location_info := LocationInfo file_0 191 4 191 25
  def loc_289 : location_info := LocationInfo file_0 192 4 192 20
  def loc_290 : location_info := LocationInfo file_0 193 4 193 14
  def loc_291 : location_info := LocationInfo file_0 194 4 194 19
  def loc_292 : location_info := LocationInfo file_0 194 4 194 7
  def loc_293 : location_info := LocationInfo file_0 194 10 194 18
  def loc_294 : location_info := LocationInfo file_0 194 10 194 18
  def loc_295 : location_info := LocationInfo file_0 193 4 193 7
  def loc_296 : location_info := LocationInfo file_0 193 5 193 7
  def loc_297 : location_info := LocationInfo file_0 193 5 193 7
  def loc_298 : location_info := LocationInfo file_0 193 10 193 13
  def loc_299 : location_info := LocationInfo file_0 193 10 193 13
  def loc_300 : location_info := LocationInfo file_0 192 4 192 13
  def loc_301 : location_info := LocationInfo file_0 192 4 192 7
  def loc_302 : location_info := LocationInfo file_0 192 4 192 7
  def loc_303 : location_info := LocationInfo file_0 192 16 192 19
  def loc_304 : location_info := LocationInfo file_0 192 16 192 19
  def loc_305 : location_info := LocationInfo file_0 192 17 192 19
  def loc_306 : location_info := LocationInfo file_0 192 17 192 19
  def loc_307 : location_info := LocationInfo file_0 191 4 191 12
  def loc_308 : location_info := LocationInfo file_0 191 15 191 24
  def loc_309 : location_info := LocationInfo file_0 191 15 191 24
  def loc_310 : location_info := LocationInfo file_0 191 15 191 18
  def loc_311 : location_info := LocationInfo file_0 191 15 191 18
  def loc_312 : location_info := LocationInfo file_0 190 8 190 29
  def loc_313 : location_info := LocationInfo file_0 190 8 190 11
  def loc_314 : location_info := LocationInfo file_0 190 8 190 11
  def loc_315 : location_info := LocationInfo file_0 190 15 190 29
  def loc_316 : location_info := LocationInfo file_0 180 15 180 17
  def loc_317 : location_info := LocationInfo file_0 180 15 180 17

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

  /- Definition of function [init]. -/
  def impl_init : function := {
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
        locinfo: loc_15 ;
        Return (LocInfoE loc_16 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_16 ((LocInfoE loc_17 (use{PtrOp} (LocInfoE loc_19 (!{PtrOp} (LocInfoE loc_20 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_21 (NULL))))))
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
          LocInfoE loc_40 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_40 (Call (LocInfoE loc_42 (global_talloc)) [ LocInfoE loc_43 (i2v (layout_of struct_list).ly_size size_t) ]))) ;
        locinfo: loc_25 ;
        LocInfoE loc_35 ((LocInfoE loc_36 (!{PtrOp} (LocInfoE loc_37 ("node")))) at{struct_list} "head") <-{ PtrOp }
          LocInfoE loc_38 (use{PtrOp} (LocInfoE loc_39 ("e"))) ;
        locinfo: loc_26 ;
        LocInfoE loc_30 ((LocInfoE loc_31 (!{PtrOp} (LocInfoE loc_32 ("node")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_33 (use{PtrOp} (LocInfoE loc_34 ("p"))) ;
        locinfo: loc_27 ;
        Return (LocInfoE loc_28 (use{PtrOp} (LocInfoE loc_29 ("node"))))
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
        locinfo: loc_84 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_84 ((LocInfoE loc_85 (use{PtrOp} (LocInfoE loc_87 (!{PtrOp} (LocInfoE loc_88 ("p")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_89 (NULL)))
        then
        locinfo: loc_81 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "node" <-{ PtrOp }
          LocInfoE loc_74 (use{PtrOp} (LocInfoE loc_76 (!{PtrOp} (LocInfoE loc_77 ("p"))))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_68 (use{PtrOp} (LocInfoE loc_69 ((LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_71 ("node")))) at{struct_list} "head"))) ;
        locinfo: loc_51 ;
        LocInfoE loc_62 (!{PtrOp} (LocInfoE loc_63 ("p"))) <-{ PtrOp }
          LocInfoE loc_64 (use{PtrOp} (LocInfoE loc_65 ((LocInfoE loc_66 (!{PtrOp} (LocInfoE loc_67 ("node")))) at{struct_list} "tail"))) ;
        locinfo: loc_52 ;
        expr: (LocInfoE loc_52 (Call (LocInfoE loc_57 (global_tfree)) [ LocInfoE loc_58 (i2v (layout_of struct_list).ly_size size_t) ,
        LocInfoE loc_59 (use{PtrOp} (LocInfoE loc_60 ("node"))) ])) ;
        locinfo: loc_53 ;
        Return (LocInfoE loc_54 (use{PtrOp} (LocInfoE loc_55 ("ret"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_81 ;
        Return (LocInfoE loc_82 (NULL))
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
        locinfo: loc_93 ;
        LocInfoE loc_123 ("w") <-{ PtrOp } LocInfoE loc_124 (NULL) ;
        locinfo: loc_94 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_119 ;
        if{IntOp i32, none}: LocInfoE loc_119 ((LocInfoE loc_120 (use{PtrOp} (LocInfoE loc_121 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_122 (NULL)))
        then
        locinfo: loc_99 ;
          Goto "#2"
        else
        locinfo: loc_95 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_99 ;
        LocInfoE loc_114 ("t") <-{ PtrOp }
          LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ((LocInfoE loc_117 (!{PtrOp} (LocInfoE loc_118 ("p")))) at{struct_list} "tail"))) ;
        locinfo: loc_100 ;
        LocInfoE loc_109 ((LocInfoE loc_110 (!{PtrOp} (LocInfoE loc_111 ("p")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_112 (use{PtrOp} (LocInfoE loc_113 ("w"))) ;
        locinfo: loc_101 ;
        LocInfoE loc_106 ("w") <-{ PtrOp }
          LocInfoE loc_107 (use{PtrOp} (LocInfoE loc_108 ("p"))) ;
        locinfo: loc_102 ;
        LocInfoE loc_103 ("p") <-{ PtrOp }
          LocInfoE loc_104 (use{PtrOp} (LocInfoE loc_105 ("t"))) ;
        locinfo: loc_94 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_95 ;
        Return (LocInfoE loc_96 (use{PtrOp} (LocInfoE loc_97 ("w"))))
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
          LocInfoE loc_153 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_153 (i2v 0 i32))) ;
        locinfo: loc_128 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_147 ;
        if{IntOp i32, none}: LocInfoE loc_147 ((LocInfoE loc_148 (use{PtrOp} (LocInfoE loc_150 (!{PtrOp} (LocInfoE loc_151 ("p")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_152 (NULL)))
        then
        locinfo: loc_133 ;
          Goto "#2"
        else
        locinfo: loc_129 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_133 ;
        LocInfoE loc_140 ("p") <-{ PtrOp }
          LocInfoE loc_141 (&(LocInfoE loc_142 ((LocInfoE loc_143 (!{PtrOp} (LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("p")))))) at{struct_list} "tail"))) ;
        locinfo: loc_134 ;
        LocInfoE loc_135 ("len") <-{ IntOp size_t }
          LocInfoE loc_136 ((LocInfoE loc_137 (use{IntOp size_t} (LocInfoE loc_138 ("len")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_139 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_139 (i2v 1 i32))))) ;
        locinfo: loc_128 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_129 ;
        Return (LocInfoE loc_130 (use{IntOp size_t} (LocInfoE loc_131 ("len"))))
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
        locinfo: loc_173 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_173 ((LocInfoE loc_174 (use{PtrOp} (LocInfoE loc_175 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_176 (NULL)))
        then
        locinfo: loc_170 ;
          Goto "#2"
        else
        locinfo: loc_159 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_159 ;
        Return (LocInfoE loc_160 ((LocInfoE loc_161 (Call (LocInfoE loc_163 (global_length_val_rec)) [ LocInfoE loc_164 (use{PtrOp} (LocInfoE loc_165 ((LocInfoE loc_166 (!{PtrOp} (LocInfoE loc_167 ("p")))) at{struct_list} "tail"))) ])) +{IntOp size_t, IntOp size_t} (LocInfoE loc_168 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_168 (i2v 1 i32))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_170 ;
        Return (LocInfoE loc_171 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_171 (i2v 0 i32))))
      ]> (
      <[ "#3" :=
        locinfo: loc_159 ;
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
          LocInfoE loc_201 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_201 (i2v 0 i32))) ;
        locinfo: loc_180 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_197 ;
        if{IntOp i32, none}: LocInfoE loc_197 ((LocInfoE loc_198 (use{PtrOp} (LocInfoE loc_199 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_200 (NULL)))
        then
        locinfo: loc_185 ;
          Goto "#2"
        else
        locinfo: loc_181 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_185 ;
        LocInfoE loc_192 ("p") <-{ PtrOp }
          LocInfoE loc_193 (use{PtrOp} (LocInfoE loc_194 ((LocInfoE loc_195 (!{PtrOp} (LocInfoE loc_196 ("p")))) at{struct_list} "tail"))) ;
        locinfo: loc_186 ;
        LocInfoE loc_187 ("len") <-{ IntOp size_t }
          LocInfoE loc_188 ((LocInfoE loc_189 (use{IntOp size_t} (LocInfoE loc_190 ("len")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_191 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_191 (i2v 1 i32))))) ;
        locinfo: loc_180 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_181 ;
        Return (LocInfoE loc_182 (use{IntOp size_t} (LocInfoE loc_183 ("len"))))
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
          LocInfoE loc_229 (use{PtrOp} (LocInfoE loc_230 ("l1"))) ;
        locinfo: loc_207 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_223 ;
        if{IntOp i32, none}: LocInfoE loc_223 ((LocInfoE loc_224 (use{PtrOp} (LocInfoE loc_226 (!{PtrOp} (LocInfoE loc_227 ("end")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_228 (NULL)))
        then
        locinfo: loc_215 ;
          Goto "#2"
        else
        locinfo: loc_208 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_215 ;
        LocInfoE loc_216 ("end") <-{ PtrOp }
          LocInfoE loc_217 (&(LocInfoE loc_218 ((LocInfoE loc_219 (!{PtrOp} (LocInfoE loc_221 (!{PtrOp} (LocInfoE loc_222 ("end")))))) at{struct_list} "tail"))) ;
        locinfo: loc_207 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_208 ;
        LocInfoE loc_210 (!{PtrOp} (LocInfoE loc_211 ("end"))) <-{ PtrOp }
          LocInfoE loc_212 (use{PtrOp} (LocInfoE loc_213 ("l2"))) ;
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
          LocInfoE loc_278 (use{PtrOp} (LocInfoE loc_279 ("p"))) ;
        locinfo: loc_236 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_272 ;
        if{IntOp i32, none}: LocInfoE loc_272 ((LocInfoE loc_273 (use{PtrOp} (LocInfoE loc_275 (!{PtrOp} (LocInfoE loc_276 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_277 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_237 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_266 (use{PtrOp} (LocInfoE loc_268 (!{PtrOp} (LocInfoE loc_269 ("prev"))))) ;
        "head" <-{ PtrOp }
          LocInfoE loc_260 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_260 (use{PtrOp} (LocInfoE loc_261 ((LocInfoE loc_262 (!{PtrOp} (LocInfoE loc_263 ("cur")))) at{struct_list} "head"))))) ;
        locinfo: loc_253 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_253 ((LocInfoE loc_254 (use{IntOp size_t} (LocInfoE loc_256 (!{PtrOp} (LocInfoE loc_257 ("head")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_258 (use{IntOp size_t} (LocInfoE loc_259 ("k")))))
        then
        locinfo: loc_250 ;
          Goto "#5"
        else
        locinfo: loc_243 ;
          Goto "#6"
      ]> (
      <[ "#3" :=
        locinfo: loc_237 ;
        Return (LocInfoE loc_238 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_238 (i2v 0 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_243 ;
        LocInfoE loc_244 ("prev") <-{ PtrOp }
          LocInfoE loc_245 (&(LocInfoE loc_246 ((LocInfoE loc_247 (!{PtrOp} (LocInfoE loc_248 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_236 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_250 ;
        Return (LocInfoE loc_251 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_251 (i2v 1 i32))))
      ]> (
      <[ "#6" :=
        locinfo: loc_243 ;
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
          LocInfoE loc_316 (use{PtrOp} (LocInfoE loc_317 ("l1"))) ;
        locinfo: loc_286 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_312 ;
        if{IntOp i32, none}: LocInfoE loc_312 ((LocInfoE loc_313 (use{PtrOp} (LocInfoE loc_314 ("cur")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_315 (NULL)))
        then
        locinfo: loc_288 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_288 ;
        LocInfoE loc_307 ("cur_tail") <-{ PtrOp }
          LocInfoE loc_308 (use{PtrOp} (LocInfoE loc_309 ((LocInfoE loc_310 (!{PtrOp} (LocInfoE loc_311 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_289 ;
        LocInfoE loc_300 ((LocInfoE loc_301 (!{PtrOp} (LocInfoE loc_302 ("cur")))) at{struct_list} "tail") <-{ PtrOp }
          LocInfoE loc_303 (use{PtrOp} (LocInfoE loc_305 (!{PtrOp} (LocInfoE loc_306 ("l2"))))) ;
        locinfo: loc_290 ;
        LocInfoE loc_296 (!{PtrOp} (LocInfoE loc_297 ("l2"))) <-{ PtrOp }
          LocInfoE loc_298 (use{PtrOp} (LocInfoE loc_299 ("cur"))) ;
        locinfo: loc_291 ;
        LocInfoE loc_292 ("cur") <-{ PtrOp }
          LocInfoE loc_293 (use{PtrOp} (LocInfoE loc_294 ("cur_tail"))) ;
        locinfo: loc_286 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> ∅)))
    )
  }
end code
end ExampleProject.src.t03_list.generated_code
