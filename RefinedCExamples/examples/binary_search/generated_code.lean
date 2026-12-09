import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.binary_search.generated_code
/- Generated from [examples/binary_search.c]. -/
section code
  def file_0 : String := "include/assume.h"
  def file_1 : String := "examples/binary_search.c"
  def file_2 : String := "include/refinedc.h"
  def file_3 : String := "include/refinedc_malloc.h"
  def loc_2 : location_info := LocationInfo file_2 66 2 66 47
  def loc_3 : location_info := LocationInfo file_2 66 9 66 46
  def loc_4 : location_info := LocationInfo file_2 66 9 66 32
  def loc_5 : location_info := LocationInfo file_2 66 33 66 37
  def loc_6 : location_info := LocationInfo file_2 66 33 66 37
  def loc_7 : location_info := LocationInfo file_2 66 39 66 45
  def loc_8 : location_info := LocationInfo file_2 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 14 2 14 12
  def loc_12 : location_info := LocationInfo file_0 19 2 19 11
  def loc_13 : location_info := LocationInfo file_0 19 9 19 10
  def loc_14 : location_info := LocationInfo file_0 14 10 14 12
  def loc_15 : location_info := LocationInfo file_0 14 8 14 9
  def loc_18 : location_info := LocationInfo file_3 38 2 38 23
  def loc_19 : location_info := LocationInfo file_3 39 2 39 42
  def loc_20 : location_info := LocationInfo file_3 40 2 40 11
  def loc_21 : location_info := LocationInfo file_3 40 9 40 10
  def loc_22 : location_info := LocationInfo file_3 40 9 40 10
  def loc_23 : location_info := LocationInfo file_3 39 26 39 42
  def loc_24 : location_info := LocationInfo file_3 39 28 39 40
  def loc_25 : location_info := LocationInfo file_3 39 28 39 37
  def loc_26 : location_info := LocationInfo file_3 39 28 39 37
  def loc_27 : location_info := LocationInfo file_3 39 2 39 42
  def loc_28 : location_info := LocationInfo file_3 39 5 39 24
  def loc_29 : location_info := LocationInfo file_3 39 5 39 6
  def loc_30 : location_info := LocationInfo file_3 39 5 39 6
  def loc_31 : location_info := LocationInfo file_3 39 10 39 24
  def loc_32 : location_info := LocationInfo file_3 38 12 38 22
  def loc_33 : location_info := LocationInfo file_3 38 12 38 18
  def loc_34 : location_info := LocationInfo file_3 38 12 38 18
  def loc_35 : location_info := LocationInfo file_3 38 19 38 21
  def loc_36 : location_info := LocationInfo file_3 38 19 38 21
  def loc_41 : location_info := LocationInfo file_1 40 2 40 22
  def loc_42 : location_info := LocationInfo file_1 46 2 53 3
  def loc_43 : location_info := LocationInfo file_1 54 2 54 11
  def loc_44 : location_info := LocationInfo file_1 54 9 54 10
  def loc_45 : location_info := LocationInfo file_1 54 9 54 10
  def loc_46 : location_info := LocationInfo file_1 46 15 53 3
  def loc_47 : location_info := LocationInfo file_1 47 4 47 31
  def loc_48 : location_info := LocationInfo file_1 48 4 52 5
  def loc_49 : location_info := LocationInfo file_1 48 24 50 7
  def loc_50 : location_info := LocationInfo file_1 49 6 49 16
  def loc_51 : location_info := LocationInfo file_1 49 6 49 7
  def loc_52 : location_info := LocationInfo file_1 49 10 49 15
  def loc_53 : location_info := LocationInfo file_1 49 10 49 11
  def loc_54 : location_info := LocationInfo file_1 49 10 49 11
  def loc_55 : location_info := LocationInfo file_1 49 14 49 15
  def loc_56 : location_info := LocationInfo file_1 50 13 52 5
  def loc_57 : location_info := LocationInfo file_1 51 6 51 12
  def loc_58 : location_info := LocationInfo file_1 51 6 51 7
  def loc_59 : location_info := LocationInfo file_1 51 10 51 11
  def loc_60 : location_info := LocationInfo file_1 51 10 51 11
  def loc_61 : location_info := LocationInfo file_1 48 8 48 22
  def loc_62 : location_info := LocationInfo file_1 48 8 48 12
  def loc_63 : location_info := LocationInfo file_1 48 8 48 12
  def loc_64 : location_info := LocationInfo file_1 48 8 48 12
  def loc_65 : location_info := LocationInfo file_1 48 13 48 18
  def loc_66 : location_info := LocationInfo file_1 48 13 48 18
  def loc_67 : location_info := LocationInfo file_1 48 13 48 18
  def loc_68 : location_info := LocationInfo file_1 48 13 48 15
  def loc_69 : location_info := LocationInfo file_1 48 13 48 15
  def loc_70 : location_info := LocationInfo file_1 48 16 48 17
  def loc_71 : location_info := LocationInfo file_1 48 16 48 17
  def loc_72 : location_info := LocationInfo file_1 48 20 48 21
  def loc_73 : location_info := LocationInfo file_1 48 20 48 21
  def loc_74 : location_info := LocationInfo file_1 47 15 47 30
  def loc_75 : location_info := LocationInfo file_1 47 15 47 16
  def loc_76 : location_info := LocationInfo file_1 47 15 47 16
  def loc_77 : location_info := LocationInfo file_1 47 19 47 30
  def loc_78 : location_info := LocationInfo file_1 47 19 47 26
  def loc_79 : location_info := LocationInfo file_1 47 20 47 21
  def loc_80 : location_info := LocationInfo file_1 47 20 47 21
  def loc_81 : location_info := LocationInfo file_1 47 24 47 25
  def loc_82 : location_info := LocationInfo file_1 47 24 47 25
  def loc_83 : location_info := LocationInfo file_1 47 29 47 30
  def loc_86 : location_info := LocationInfo file_1 46 8 46 13
  def loc_87 : location_info := LocationInfo file_1 46 8 46 9
  def loc_88 : location_info := LocationInfo file_1 46 8 46 9
  def loc_89 : location_info := LocationInfo file_1 46 12 46 13
  def loc_90 : location_info := LocationInfo file_1 46 12 46 13
  def loc_91 : location_info := LocationInfo file_1 40 20 40 21
  def loc_92 : location_info := LocationInfo file_1 40 20 40 21
  def loc_95 : location_info := LocationInfo file_1 40 13 40 14
  def loc_100 : location_info := LocationInfo file_1 63 2 63 26
  def loc_101 : location_info := LocationInfo file_1 64 2 64 20
  def loc_102 : location_info := LocationInfo file_1 64 9 64 19
  def loc_103 : location_info := LocationInfo file_1 64 9 64 12
  def loc_104 : location_info := LocationInfo file_1 64 9 64 12
  def loc_105 : location_info := LocationInfo file_1 64 10 64 12
  def loc_106 : location_info := LocationInfo file_1 64 10 64 12
  def loc_107 : location_info := LocationInfo file_1 64 16 64 19
  def loc_108 : location_info := LocationInfo file_1 64 16 64 19
  def loc_109 : location_info := LocationInfo file_1 64 17 64 19
  def loc_110 : location_info := LocationInfo file_1 64 17 64 19
  def loc_111 : location_info := LocationInfo file_1 63 24 63 25
  def loc_112 : location_info := LocationInfo file_1 63 24 63 25
  def loc_115 : location_info := LocationInfo file_1 63 15 63 16
  def loc_116 : location_info := LocationInfo file_1 63 15 63 16
  def loc_121 : location_info := LocationInfo file_1 72 2 72 18
  def loc_122 : location_info := LocationInfo file_1 73 2 73 36
  def loc_123 : location_info := LocationInfo file_1 74 2 74 36
  def loc_124 : location_info := LocationInfo file_1 75 2 75 36
  def loc_125 : location_info := LocationInfo file_1 76 2 76 36
  def loc_126 : location_info := LocationInfo file_1 77 2 77 36
  def loc_127 : location_info := LocationInfo file_1 78 2 78 15
  def loc_128 : location_info := LocationInfo file_1 79 2 79 15
  def loc_129 : location_info := LocationInfo file_1 80 2 80 15
  def loc_130 : location_info := LocationInfo file_1 81 2 81 15
  def loc_131 : location_info := LocationInfo file_1 82 2 82 15
  def loc_132 : location_info := LocationInfo file_1 84 2 84 20
  def loc_133 : location_info := LocationInfo file_1 85 2 85 66
  def loc_134 : location_info := LocationInfo file_1 86 2 86 19
  def loc_135 : location_info := LocationInfo file_1 88 2 88 16
  def loc_136 : location_info := LocationInfo file_1 89 2 89 16
  def loc_137 : location_info := LocationInfo file_1 90 2 90 16
  def loc_138 : location_info := LocationInfo file_1 91 2 91 16
  def loc_139 : location_info := LocationInfo file_1 92 2 92 16
  def loc_140 : location_info := LocationInfo file_1 92 2 92 6
  def loc_141 : location_info := LocationInfo file_1 92 2 92 6
  def loc_142 : location_info := LocationInfo file_1 92 7 92 14
  def loc_143 : location_info := LocationInfo file_1 92 7 92 14
  def loc_144 : location_info := LocationInfo file_1 92 7 92 14
  def loc_145 : location_info := LocationInfo file_1 92 7 92 11
  def loc_146 : location_info := LocationInfo file_1 92 7 92 11
  def loc_147 : location_info := LocationInfo file_1 92 12 92 13
  def loc_148 : location_info := LocationInfo file_1 91 2 91 6
  def loc_149 : location_info := LocationInfo file_1 91 2 91 6
  def loc_150 : location_info := LocationInfo file_1 91 7 91 14
  def loc_151 : location_info := LocationInfo file_1 91 7 91 14
  def loc_152 : location_info := LocationInfo file_1 91 7 91 14
  def loc_153 : location_info := LocationInfo file_1 91 7 91 11
  def loc_154 : location_info := LocationInfo file_1 91 7 91 11
  def loc_155 : location_info := LocationInfo file_1 91 12 91 13
  def loc_156 : location_info := LocationInfo file_1 90 2 90 6
  def loc_157 : location_info := LocationInfo file_1 90 2 90 6
  def loc_158 : location_info := LocationInfo file_1 90 7 90 14
  def loc_159 : location_info := LocationInfo file_1 90 7 90 14
  def loc_160 : location_info := LocationInfo file_1 90 7 90 14
  def loc_161 : location_info := LocationInfo file_1 90 7 90 11
  def loc_162 : location_info := LocationInfo file_1 90 7 90 11
  def loc_163 : location_info := LocationInfo file_1 90 12 90 13
  def loc_164 : location_info := LocationInfo file_1 89 2 89 6
  def loc_165 : location_info := LocationInfo file_1 89 2 89 6
  def loc_166 : location_info := LocationInfo file_1 89 7 89 14
  def loc_167 : location_info := LocationInfo file_1 89 7 89 14
  def loc_168 : location_info := LocationInfo file_1 89 7 89 14
  def loc_169 : location_info := LocationInfo file_1 89 7 89 11
  def loc_170 : location_info := LocationInfo file_1 89 7 89 11
  def loc_171 : location_info := LocationInfo file_1 89 12 89 13
  def loc_172 : location_info := LocationInfo file_1 88 2 88 6
  def loc_173 : location_info := LocationInfo file_1 88 2 88 6
  def loc_174 : location_info := LocationInfo file_1 88 7 88 14
  def loc_175 : location_info := LocationInfo file_1 88 7 88 14
  def loc_176 : location_info := LocationInfo file_1 88 7 88 14
  def loc_177 : location_info := LocationInfo file_1 88 7 88 11
  def loc_178 : location_info := LocationInfo file_1 88 7 88 11
  def loc_179 : location_info := LocationInfo file_1 88 12 88 13
  def loc_180 : location_info := LocationInfo file_1 86 9 86 17
  def loc_181 : location_info := LocationInfo file_1 86 9 86 12
  def loc_182 : location_info := LocationInfo file_1 86 9 86 12
  def loc_183 : location_info := LocationInfo file_1 86 16 86 17
  def loc_184 : location_info := LocationInfo file_1 85 12 85 65
  def loc_185 : location_info := LocationInfo file_1 85 12 85 25
  def loc_186 : location_info := LocationInfo file_1 85 12 85 25
  def loc_187 : location_info := LocationInfo file_1 85 26 85 37
  def loc_188 : location_info := LocationInfo file_1 85 39 85 52
  def loc_189 : location_info := LocationInfo file_1 85 48 85 52
  def loc_190 : location_info := LocationInfo file_1 85 48 85 52
  def loc_191 : location_info := LocationInfo file_1 85 54 85 55
  def loc_192 : location_info := LocationInfo file_1 85 57 85 64
  def loc_193 : location_info := LocationInfo file_1 85 58 85 64
  def loc_196 : location_info := LocationInfo file_1 84 18 84 19
  def loc_199 : location_info := LocationInfo file_1 82 2 82 10
  def loc_200 : location_info := LocationInfo file_1 82 3 82 10
  def loc_201 : location_info := LocationInfo file_1 82 3 82 10
  def loc_202 : location_info := LocationInfo file_1 82 3 82 10
  def loc_203 : location_info := LocationInfo file_1 82 3 82 7
  def loc_204 : location_info := LocationInfo file_1 82 3 82 7
  def loc_205 : location_info := LocationInfo file_1 82 8 82 9
  def loc_206 : location_info := LocationInfo file_1 82 13 82 14
  def loc_207 : location_info := LocationInfo file_1 81 2 81 10
  def loc_208 : location_info := LocationInfo file_1 81 3 81 10
  def loc_209 : location_info := LocationInfo file_1 81 3 81 10
  def loc_210 : location_info := LocationInfo file_1 81 3 81 10
  def loc_211 : location_info := LocationInfo file_1 81 3 81 7
  def loc_212 : location_info := LocationInfo file_1 81 3 81 7
  def loc_213 : location_info := LocationInfo file_1 81 8 81 9
  def loc_214 : location_info := LocationInfo file_1 81 13 81 14
  def loc_215 : location_info := LocationInfo file_1 80 2 80 10
  def loc_216 : location_info := LocationInfo file_1 80 3 80 10
  def loc_217 : location_info := LocationInfo file_1 80 3 80 10
  def loc_218 : location_info := LocationInfo file_1 80 3 80 10
  def loc_219 : location_info := LocationInfo file_1 80 3 80 7
  def loc_220 : location_info := LocationInfo file_1 80 3 80 7
  def loc_221 : location_info := LocationInfo file_1 80 8 80 9
  def loc_222 : location_info := LocationInfo file_1 80 13 80 14
  def loc_223 : location_info := LocationInfo file_1 79 2 79 10
  def loc_224 : location_info := LocationInfo file_1 79 3 79 10
  def loc_225 : location_info := LocationInfo file_1 79 3 79 10
  def loc_226 : location_info := LocationInfo file_1 79 3 79 10
  def loc_227 : location_info := LocationInfo file_1 79 3 79 7
  def loc_228 : location_info := LocationInfo file_1 79 3 79 7
  def loc_229 : location_info := LocationInfo file_1 79 8 79 9
  def loc_230 : location_info := LocationInfo file_1 79 13 79 14
  def loc_231 : location_info := LocationInfo file_1 78 2 78 10
  def loc_232 : location_info := LocationInfo file_1 78 3 78 10
  def loc_233 : location_info := LocationInfo file_1 78 3 78 10
  def loc_234 : location_info := LocationInfo file_1 78 3 78 10
  def loc_235 : location_info := LocationInfo file_1 78 3 78 7
  def loc_236 : location_info := LocationInfo file_1 78 3 78 7
  def loc_237 : location_info := LocationInfo file_1 78 8 78 9
  def loc_238 : location_info := LocationInfo file_1 78 13 78 14
  def loc_239 : location_info := LocationInfo file_1 77 2 77 9
  def loc_240 : location_info := LocationInfo file_1 77 2 77 9
  def loc_241 : location_info := LocationInfo file_1 77 2 77 6
  def loc_242 : location_info := LocationInfo file_1 77 2 77 6
  def loc_243 : location_info := LocationInfo file_1 77 7 77 8
  def loc_244 : location_info := LocationInfo file_1 77 12 77 35
  def loc_245 : location_info := LocationInfo file_1 77 12 77 19
  def loc_246 : location_info := LocationInfo file_1 77 12 77 19
  def loc_247 : location_info := LocationInfo file_1 77 20 77 34
  def loc_248 : location_info := LocationInfo file_1 76 2 76 9
  def loc_249 : location_info := LocationInfo file_1 76 2 76 9
  def loc_250 : location_info := LocationInfo file_1 76 2 76 6
  def loc_251 : location_info := LocationInfo file_1 76 2 76 6
  def loc_252 : location_info := LocationInfo file_1 76 7 76 8
  def loc_253 : location_info := LocationInfo file_1 76 12 76 35
  def loc_254 : location_info := LocationInfo file_1 76 12 76 19
  def loc_255 : location_info := LocationInfo file_1 76 12 76 19
  def loc_256 : location_info := LocationInfo file_1 76 20 76 34
  def loc_257 : location_info := LocationInfo file_1 75 2 75 9
  def loc_258 : location_info := LocationInfo file_1 75 2 75 9
  def loc_259 : location_info := LocationInfo file_1 75 2 75 6
  def loc_260 : location_info := LocationInfo file_1 75 2 75 6
  def loc_261 : location_info := LocationInfo file_1 75 7 75 8
  def loc_262 : location_info := LocationInfo file_1 75 12 75 35
  def loc_263 : location_info := LocationInfo file_1 75 12 75 19
  def loc_264 : location_info := LocationInfo file_1 75 12 75 19
  def loc_265 : location_info := LocationInfo file_1 75 20 75 34
  def loc_266 : location_info := LocationInfo file_1 74 2 74 9
  def loc_267 : location_info := LocationInfo file_1 74 2 74 9
  def loc_268 : location_info := LocationInfo file_1 74 2 74 6
  def loc_269 : location_info := LocationInfo file_1 74 2 74 6
  def loc_270 : location_info := LocationInfo file_1 74 7 74 8
  def loc_271 : location_info := LocationInfo file_1 74 12 74 35
  def loc_272 : location_info := LocationInfo file_1 74 12 74 19
  def loc_273 : location_info := LocationInfo file_1 74 12 74 19
  def loc_274 : location_info := LocationInfo file_1 74 20 74 34
  def loc_275 : location_info := LocationInfo file_1 73 2 73 9
  def loc_276 : location_info := LocationInfo file_1 73 2 73 9
  def loc_277 : location_info := LocationInfo file_1 73 2 73 6
  def loc_278 : location_info := LocationInfo file_1 73 2 73 6
  def loc_279 : location_info := LocationInfo file_1 73 7 73 8
  def loc_280 : location_info := LocationInfo file_1 73 12 73 35
  def loc_281 : location_info := LocationInfo file_1 73 12 73 19
  def loc_282 : location_info := LocationInfo file_1 73 12 73 19
  def loc_283 : location_info := LocationInfo file_1 73 20 73 34

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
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

  /- Definition of function [safe_exit]. -/
  def impl_safe_exit : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_15 ;
        if{IntOp i32, none}: LocInfoE loc_15 (i2v 1 i32)
        then
        locinfo: loc_11 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (i2v 0 i32))
      ]> ∅)))
    )
  }

  /- Definition of function [xmalloc]. -/
  def impl_xmalloc (global_malloc global_safe_exit : loc): function := {
    f_args := [
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
      ("p", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "p" <-{ PtrOp }
          LocInfoE loc_32 (Call (LocInfoE loc_34 (global_malloc)) [ LocInfoE loc_35 (use{IntOp size_t} (LocInfoE loc_36 ("sz"))) ]) ;
        locinfo: loc_28 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_28 ((LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_31 (NULL)))
        then
        locinfo: loc_24 ;
          Goto "#2"
        else
        locinfo: loc_20 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_20 ;
        Return (LocInfoE loc_21 (use{PtrOp} (LocInfoE loc_22 ("p"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_24 ;
        expr: (LocInfoE loc_24 (Call (LocInfoE loc_26 (global_safe_exit)) [  ])) ;
        locinfo: loc_20 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_20 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [binary_search]. -/
  def impl_binary_search : function := {
    f_args := [
      ("comp", void*),
      ("xs", void*),
      ("n", it_layout size_t),
      ("x", void*)
    ],
    f_local_vars := [
      ("r", it_layout size_t),
      ("l", it_layout size_t),
      ("k", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "l" <-{ IntOp size_t }
          LocInfoE loc_95 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_95 (i2v 0 i32))) ;
        "r" <-{ IntOp size_t }
          LocInfoE loc_91 (use{IntOp size_t} (LocInfoE loc_92 ("n"))) ;
        locinfo: loc_42 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_86 ;
        if{IntOp i32, none}: LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp size_t} (LocInfoE loc_88 ("l")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_89 (use{IntOp size_t} (LocInfoE loc_90 ("r")))))
        then
        Goto "#2"
        else
        locinfo: loc_43 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "k" <-{ IntOp size_t }
          LocInfoE loc_74 ((LocInfoE loc_75 (use{IntOp size_t} (LocInfoE loc_76 ("l")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_77 ((LocInfoE loc_78 ((LocInfoE loc_79 (use{IntOp size_t} (LocInfoE loc_80 ("r")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_81 (use{IntOp size_t} (LocInfoE loc_82 ("l")))))) /{IntOp size_t, IntOp size_t} (LocInfoE loc_83 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_83 (i2v 2 i32))))))) ;
        locinfo: loc_61 ;
        if{BoolOp, none}: LocInfoE loc_61 (Call (LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("comp")))) [ LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_67 ((LocInfoE loc_68 (!{PtrOp} (LocInfoE loc_69 ("xs")))) at_offset{void*, PtrOp, IntOp size_t} (LocInfoE loc_70 (use{IntOp size_t} (LocInfoE loc_71 ("k"))))))) ,
                          LocInfoE loc_72 (use{PtrOp} (LocInfoE loc_73 ("x"))) ])
        then
        locinfo: loc_50 ;
          Goto "#4"
        else
        locinfo: loc_57 ;
          Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_43 ;
        Return (LocInfoE loc_44 (use{IntOp size_t} (LocInfoE loc_45 ("l"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_50 ;
        LocInfoE loc_51 ("l") <-{ IntOp size_t }
          LocInfoE loc_52 ((LocInfoE loc_53 (use{IntOp size_t} (LocInfoE loc_54 ("k")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_55 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_55 (i2v 1 i32))))) ;
        locinfo: loc_42 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_57 ;
        LocInfoE loc_58 ("r") <-{ IntOp size_t }
          LocInfoE loc_59 (use{IntOp size_t} (LocInfoE loc_60 ("k"))) ;
        locinfo: loc_42 ;
        Goto "#1"
      ]> ∅)))))
    )
  }

  /- Definition of function [compare_int]. -/
  def impl_compare_int : function := {
    f_args := [
      ("x", void*),
      ("y", void*)
    ],
    f_local_vars := [
      ("xi", void*),
      ("yi", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "xi" <-{ PtrOp }
          LocInfoE loc_115 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ("x"))))) ;
        "yi" <-{ PtrOp }
          LocInfoE loc_111 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_111 (use{PtrOp} (LocInfoE loc_112 ("y"))))) ;
        locinfo: loc_101 ;
        Return (LocInfoE loc_102 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_102 ((LocInfoE loc_103 (use{IntOp size_t} (LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("xi")))))) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_107 (use{IntOp size_t} (LocInfoE loc_109 (!{PtrOp} (LocInfoE loc_110 ("yi"))))))))))
      ]> ∅
    )
  }

  /- Definition of function [test]. -/
  def impl_test (global_binary_search global_compare_int global_free global_xmalloc : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("res", it_layout i32),
      ("ptrs", mk_array_layout void* 5),
      ("needle", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_122 ;
        LocInfoE loc_276 ((LocInfoE loc_278 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_279 (i2v 0 i32))) <-{ PtrOp }
          LocInfoE loc_280 (Call (LocInfoE loc_282 (global_xmalloc)) [ LocInfoE loc_283 (i2v (it_layout size_t).ly_size size_t) ]) ;
        locinfo: loc_123 ;
        LocInfoE loc_267 ((LocInfoE loc_269 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_270 (i2v 1 i32))) <-{ PtrOp }
          LocInfoE loc_271 (Call (LocInfoE loc_273 (global_xmalloc)) [ LocInfoE loc_274 (i2v (it_layout size_t).ly_size size_t) ]) ;
        locinfo: loc_124 ;
        LocInfoE loc_258 ((LocInfoE loc_260 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_261 (i2v 2 i32))) <-{ PtrOp }
          LocInfoE loc_262 (Call (LocInfoE loc_264 (global_xmalloc)) [ LocInfoE loc_265 (i2v (it_layout size_t).ly_size size_t) ]) ;
        locinfo: loc_125 ;
        LocInfoE loc_249 ((LocInfoE loc_251 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_252 (i2v 3 i32))) <-{ PtrOp }
          LocInfoE loc_253 (Call (LocInfoE loc_255 (global_xmalloc)) [ LocInfoE loc_256 (i2v (it_layout size_t).ly_size size_t) ]) ;
        locinfo: loc_126 ;
        LocInfoE loc_240 ((LocInfoE loc_242 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_243 (i2v 4 i32))) <-{ PtrOp }
          LocInfoE loc_244 (Call (LocInfoE loc_246 (global_xmalloc)) [ LocInfoE loc_247 (i2v (it_layout size_t).ly_size size_t) ]) ;
        locinfo: loc_127 ;
        LocInfoE loc_232 (!{PtrOp} (LocInfoE loc_234 ((LocInfoE loc_236 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_237 (i2v 0 i32))))) <-{ IntOp size_t }
          LocInfoE loc_238 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_238 (i2v 0 i32))) ;
        locinfo: loc_128 ;
        LocInfoE loc_224 (!{PtrOp} (LocInfoE loc_226 ((LocInfoE loc_228 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_229 (i2v 1 i32))))) <-{ IntOp size_t }
          LocInfoE loc_230 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_230 (i2v 1 i32))) ;
        locinfo: loc_129 ;
        LocInfoE loc_216 (!{PtrOp} (LocInfoE loc_218 ((LocInfoE loc_220 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_221 (i2v 2 i32))))) <-{ IntOp size_t }
          LocInfoE loc_222 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_222 (i2v 2 i32))) ;
        locinfo: loc_130 ;
        LocInfoE loc_208 (!{PtrOp} (LocInfoE loc_210 ((LocInfoE loc_212 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_213 (i2v 3 i32))))) <-{ IntOp size_t }
          LocInfoE loc_214 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_214 (i2v 3 i32))) ;
        locinfo: loc_131 ;
        LocInfoE loc_200 (!{PtrOp} (LocInfoE loc_202 ((LocInfoE loc_204 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_205 (i2v 4 i32))))) <-{ IntOp size_t }
          LocInfoE loc_206 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_206 (i2v 4 i32))) ;
        "needle" <-{ IntOp size_t }
          LocInfoE loc_196 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_196 (i2v 2 i32))) ;
        "res" <-{ IntOp i32 }
          LocInfoE loc_184 (UnOp (CastOp <| IntOp i32) (IntOp size_t) (LocInfoE loc_184 (Call (LocInfoE loc_186 (global_binary_search)) [ LocInfoE loc_187 (global_compare_int) ,
          LocInfoE loc_188 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_189 (&(LocInfoE loc_190 ("ptrs"))))) ,
          LocInfoE loc_191 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_191 (i2v 5 i32))) ,
          LocInfoE loc_192 (&(LocInfoE loc_193 ("needle"))) ]))) ;
        locinfo: loc_134 ;
        assert{IntOp i32}: (LocInfoE loc_180 ((LocInfoE loc_181 (use{IntOp i32} (LocInfoE loc_182 ("res")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_183 (i2v 3 i32)))) ;
        locinfo: loc_135 ;
        expr: (LocInfoE loc_135 (Call (LocInfoE loc_173 (global_free)) [ LocInfoE loc_174 (use{PtrOp} (LocInfoE loc_176 ((LocInfoE loc_178 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_179 (i2v 0 i32))))) ])) ;
        locinfo: loc_136 ;
        expr: (LocInfoE loc_136 (Call (LocInfoE loc_165 (global_free)) [ LocInfoE loc_166 (use{PtrOp} (LocInfoE loc_168 ((LocInfoE loc_170 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_171 (i2v 1 i32))))) ])) ;
        locinfo: loc_137 ;
        expr: (LocInfoE loc_137 (Call (LocInfoE loc_157 (global_free)) [ LocInfoE loc_158 (use{PtrOp} (LocInfoE loc_160 ((LocInfoE loc_162 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_163 (i2v 2 i32))))) ])) ;
        locinfo: loc_138 ;
        expr: (LocInfoE loc_138 (Call (LocInfoE loc_149 (global_free)) [ LocInfoE loc_150 (use{PtrOp} (LocInfoE loc_152 ((LocInfoE loc_154 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_155 (i2v 3 i32))))) ])) ;
        locinfo: loc_139 ;
        expr: (LocInfoE loc_139 (Call (LocInfoE loc_141 (global_free)) [ LocInfoE loc_142 (use{PtrOp} (LocInfoE loc_144 ((LocInfoE loc_146 ("ptrs")) at_offset{void*, PtrOp, IntOp i32} (LocInfoE loc_147 (i2v 4 i32))))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.binary_search.generated_code
