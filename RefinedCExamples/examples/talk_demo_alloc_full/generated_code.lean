import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.talk_demo_alloc_full.generated_code
/- Generated from [examples/talk_demo_alloc_full.c]. -/
section code
  def file_0 : String := "examples/talk_demo_alloc_full.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 33 2 33 40
  def loc_12 : location_info := LocationInfo file_0 34 2 34 15
  def loc_13 : location_info := LocationInfo file_0 35 2 35 28
  def loc_14 : location_info := LocationInfo file_0 35 9 35 27
  def loc_15 : location_info := LocationInfo file_0 35 9 35 18
  def loc_16 : location_info := LocationInfo file_0 35 9 35 18
  def loc_17 : location_info := LocationInfo file_0 35 9 35 10
  def loc_18 : location_info := LocationInfo file_0 35 9 35 10
  def loc_19 : location_info := LocationInfo file_0 35 21 35 27
  def loc_20 : location_info := LocationInfo file_0 35 21 35 27
  def loc_21 : location_info := LocationInfo file_0 35 21 35 22
  def loc_22 : location_info := LocationInfo file_0 35 21 35 22
  def loc_23 : location_info := LocationInfo file_0 34 2 34 8
  def loc_24 : location_info := LocationInfo file_0 34 2 34 3
  def loc_25 : location_info := LocationInfo file_0 34 2 34 3
  def loc_26 : location_info := LocationInfo file_0 34 2 34 15
  def loc_27 : location_info := LocationInfo file_0 34 2 34 15
  def loc_28 : location_info := LocationInfo file_0 34 2 34 8
  def loc_29 : location_info := LocationInfo file_0 34 2 34 3
  def loc_30 : location_info := LocationInfo file_0 34 2 34 3
  def loc_31 : location_info := LocationInfo file_0 34 12 34 14
  def loc_32 : location_info := LocationInfo file_0 34 12 34 14
  def loc_33 : location_info := LocationInfo file_0 33 18 33 40
  def loc_34 : location_info := LocationInfo file_0 33 25 33 39
  def loc_35 : location_info := LocationInfo file_0 33 2 33 40
  def loc_36 : location_info := LocationInfo file_0 33 5 33 16
  def loc_37 : location_info := LocationInfo file_0 33 5 33 7
  def loc_38 : location_info := LocationInfo file_0 33 5 33 7
  def loc_39 : location_info := LocationInfo file_0 33 10 33 16
  def loc_40 : location_info := LocationInfo file_0 33 10 33 16
  def loc_41 : location_info := LocationInfo file_0 33 10 33 11
  def loc_42 : location_info := LocationInfo file_0 33 10 33 11
  def loc_45 : location_info := LocationInfo file_0 42 2 42 40
  def loc_46 : location_info := LocationInfo file_0 43 2 43 15
  def loc_47 : location_info := LocationInfo file_0 44 2 44 28
  def loc_48 : location_info := LocationInfo file_0 44 9 44 27
  def loc_49 : location_info := LocationInfo file_0 44 9 44 18
  def loc_50 : location_info := LocationInfo file_0 44 9 44 18
  def loc_51 : location_info := LocationInfo file_0 44 9 44 10
  def loc_52 : location_info := LocationInfo file_0 44 9 44 10
  def loc_53 : location_info := LocationInfo file_0 44 21 44 27
  def loc_54 : location_info := LocationInfo file_0 44 21 44 27
  def loc_55 : location_info := LocationInfo file_0 44 21 44 22
  def loc_56 : location_info := LocationInfo file_0 44 21 44 22
  def loc_57 : location_info := LocationInfo file_0 43 2 43 8
  def loc_58 : location_info := LocationInfo file_0 43 2 43 3
  def loc_59 : location_info := LocationInfo file_0 43 2 43 3
  def loc_60 : location_info := LocationInfo file_0 43 2 43 15
  def loc_61 : location_info := LocationInfo file_0 43 2 43 15
  def loc_62 : location_info := LocationInfo file_0 43 2 43 8
  def loc_63 : location_info := LocationInfo file_0 43 2 43 3
  def loc_64 : location_info := LocationInfo file_0 43 2 43 3
  def loc_65 : location_info := LocationInfo file_0 43 12 43 14
  def loc_66 : location_info := LocationInfo file_0 43 12 43 14
  def loc_67 : location_info := LocationInfo file_0 42 18 42 40
  def loc_68 : location_info := LocationInfo file_0 42 25 42 39
  def loc_69 : location_info := LocationInfo file_0 42 2 42 40
  def loc_70 : location_info := LocationInfo file_0 42 5 42 16
  def loc_71 : location_info := LocationInfo file_0 42 5 42 7
  def loc_72 : location_info := LocationInfo file_0 42 5 42 7
  def loc_73 : location_info := LocationInfo file_0 42 10 42 16
  def loc_74 : location_info := LocationInfo file_0 42 10 42 16
  def loc_75 : location_info := LocationInfo file_0 42 10 42 11
  def loc_76 : location_info := LocationInfo file_0 42 10 42 11
  def loc_79 : location_info := LocationInfo file_0 51 2 51 48
  def loc_80 : location_info := LocationInfo file_0 52 2 52 37
  def loc_81 : location_info := LocationInfo file_0 53 2 53 11
  def loc_82 : location_info := LocationInfo file_0 53 2 53 6
  def loc_83 : location_info := LocationInfo file_0 53 2 53 3
  def loc_84 : location_info := LocationInfo file_0 53 2 53 3
  def loc_85 : location_info := LocationInfo file_0 53 9 53 10
  def loc_86 : location_info := LocationInfo file_0 52 26 52 37
  def loc_87 : location_info := LocationInfo file_0 52 28 52 35
  def loc_89 : location_info := LocationInfo file_0 52 2 52 37
  def loc_90 : location_info := LocationInfo file_0 52 5 52 24
  def loc_91 : location_info := LocationInfo file_0 52 5 52 6
  def loc_92 : location_info := LocationInfo file_0 52 5 52 6
  def loc_93 : location_info := LocationInfo file_0 52 10 52 24
  def loc_94 : location_info := LocationInfo file_0 51 18 51 47
  def loc_95 : location_info := LocationInfo file_0 51 18 51 25
  def loc_96 : location_info := LocationInfo file_0 51 18 51 25
  def loc_97 : location_info := LocationInfo file_0 51 26 51 27
  def loc_98 : location_info := LocationInfo file_0 51 26 51 27
  def loc_99 : location_info := LocationInfo file_0 51 29 51 46
  def loc_104 : location_info := LocationInfo file_0 62 2 62 40
  def loc_105 : location_info := LocationInfo file_0 63 2 63 15
  def loc_106 : location_info := LocationInfo file_0 64 2 64 28
  def loc_107 : location_info := LocationInfo file_0 64 9 64 27
  def loc_108 : location_info := LocationInfo file_0 64 9 64 18
  def loc_109 : location_info := LocationInfo file_0 64 9 64 18
  def loc_110 : location_info := LocationInfo file_0 64 9 64 10
  def loc_111 : location_info := LocationInfo file_0 64 9 64 10
  def loc_112 : location_info := LocationInfo file_0 64 21 64 27
  def loc_113 : location_info := LocationInfo file_0 64 21 64 27
  def loc_114 : location_info := LocationInfo file_0 64 21 64 22
  def loc_115 : location_info := LocationInfo file_0 64 21 64 22
  def loc_116 : location_info := LocationInfo file_0 63 2 63 8
  def loc_117 : location_info := LocationInfo file_0 63 2 63 3
  def loc_118 : location_info := LocationInfo file_0 63 2 63 3
  def loc_119 : location_info := LocationInfo file_0 63 2 63 15
  def loc_120 : location_info := LocationInfo file_0 63 2 63 15
  def loc_121 : location_info := LocationInfo file_0 63 2 63 8
  def loc_122 : location_info := LocationInfo file_0 63 2 63 3
  def loc_123 : location_info := LocationInfo file_0 63 2 63 3
  def loc_124 : location_info := LocationInfo file_0 63 12 63 14
  def loc_125 : location_info := LocationInfo file_0 63 12 63 14
  def loc_126 : location_info := LocationInfo file_0 62 18 62 40
  def loc_127 : location_info := LocationInfo file_0 62 25 62 39
  def loc_128 : location_info := LocationInfo file_0 62 2 62 40
  def loc_129 : location_info := LocationInfo file_0 62 5 62 16
  def loc_130 : location_info := LocationInfo file_0 62 5 62 7
  def loc_131 : location_info := LocationInfo file_0 62 5 62 7
  def loc_132 : location_info := LocationInfo file_0 62 10 62 16
  def loc_133 : location_info := LocationInfo file_0 62 10 62 16
  def loc_134 : location_info := LocationInfo file_0 62 10 62 11
  def loc_135 : location_info := LocationInfo file_0 62 10 62 11
  def loc_138 : location_info := LocationInfo file_0 72 2 72 40
  def loc_139 : location_info := LocationInfo file_0 73 2 73 15
  def loc_140 : location_info := LocationInfo file_0 74 2 74 28
  def loc_141 : location_info := LocationInfo file_0 74 9 74 27
  def loc_142 : location_info := LocationInfo file_0 74 9 74 18
  def loc_143 : location_info := LocationInfo file_0 74 9 74 18
  def loc_144 : location_info := LocationInfo file_0 74 9 74 10
  def loc_145 : location_info := LocationInfo file_0 74 9 74 10
  def loc_146 : location_info := LocationInfo file_0 74 21 74 27
  def loc_147 : location_info := LocationInfo file_0 74 21 74 27
  def loc_148 : location_info := LocationInfo file_0 74 21 74 22
  def loc_149 : location_info := LocationInfo file_0 74 21 74 22
  def loc_150 : location_info := LocationInfo file_0 73 2 73 8
  def loc_151 : location_info := LocationInfo file_0 73 2 73 3
  def loc_152 : location_info := LocationInfo file_0 73 2 73 3
  def loc_153 : location_info := LocationInfo file_0 73 2 73 15
  def loc_154 : location_info := LocationInfo file_0 73 2 73 15
  def loc_155 : location_info := LocationInfo file_0 73 2 73 8
  def loc_156 : location_info := LocationInfo file_0 73 2 73 3
  def loc_157 : location_info := LocationInfo file_0 73 2 73 3
  def loc_158 : location_info := LocationInfo file_0 73 12 73 14
  def loc_159 : location_info := LocationInfo file_0 73 12 73 14
  def loc_160 : location_info := LocationInfo file_0 72 18 72 40
  def loc_161 : location_info := LocationInfo file_0 72 25 72 39
  def loc_162 : location_info := LocationInfo file_0 72 2 72 40
  def loc_163 : location_info := LocationInfo file_0 72 5 72 16
  def loc_164 : location_info := LocationInfo file_0 72 5 72 7
  def loc_165 : location_info := LocationInfo file_0 72 5 72 7
  def loc_166 : location_info := LocationInfo file_0 72 10 72 16
  def loc_167 : location_info := LocationInfo file_0 72 10 72 16
  def loc_168 : location_info := LocationInfo file_0 72 10 72 11
  def loc_169 : location_info := LocationInfo file_0 72 10 72 11
  def loc_172 : location_info := LocationInfo file_0 82 2 82 40
  def loc_173 : location_info := LocationInfo file_0 83 2 83 15
  def loc_174 : location_info := LocationInfo file_0 84 2 84 28
  def loc_175 : location_info := LocationInfo file_0 84 9 84 27
  def loc_176 : location_info := LocationInfo file_0 84 9 84 18
  def loc_177 : location_info := LocationInfo file_0 84 9 84 18
  def loc_178 : location_info := LocationInfo file_0 84 9 84 10
  def loc_179 : location_info := LocationInfo file_0 84 9 84 10
  def loc_180 : location_info := LocationInfo file_0 84 21 84 27
  def loc_181 : location_info := LocationInfo file_0 84 21 84 27
  def loc_182 : location_info := LocationInfo file_0 84 21 84 22
  def loc_183 : location_info := LocationInfo file_0 84 21 84 22
  def loc_184 : location_info := LocationInfo file_0 83 2 83 8
  def loc_185 : location_info := LocationInfo file_0 83 2 83 3
  def loc_186 : location_info := LocationInfo file_0 83 2 83 3
  def loc_187 : location_info := LocationInfo file_0 83 2 83 15
  def loc_188 : location_info := LocationInfo file_0 83 2 83 15
  def loc_189 : location_info := LocationInfo file_0 83 2 83 8
  def loc_190 : location_info := LocationInfo file_0 83 2 83 3
  def loc_191 : location_info := LocationInfo file_0 83 2 83 3
  def loc_192 : location_info := LocationInfo file_0 83 12 83 14
  def loc_193 : location_info := LocationInfo file_0 83 12 83 14
  def loc_194 : location_info := LocationInfo file_0 82 18 82 40
  def loc_195 : location_info := LocationInfo file_0 82 25 82 39
  def loc_196 : location_info := LocationInfo file_0 82 2 82 40
  def loc_197 : location_info := LocationInfo file_0 82 5 82 16
  def loc_198 : location_info := LocationInfo file_0 82 5 82 7
  def loc_199 : location_info := LocationInfo file_0 82 5 82 7
  def loc_200 : location_info := LocationInfo file_0 82 10 82 16
  def loc_201 : location_info := LocationInfo file_0 82 10 82 16
  def loc_202 : location_info := LocationInfo file_0 82 10 82 11
  def loc_203 : location_info := LocationInfo file_0 82 10 82 11
  def loc_206 : location_info := LocationInfo file_0 89 2 89 51
  def loc_207 : location_info := LocationInfo file_0 90 2 90 37
  def loc_208 : location_info := LocationInfo file_0 91 2 91 11
  def loc_209 : location_info := LocationInfo file_0 92 2 92 51
  def loc_210 : location_info := LocationInfo file_0 93 2 93 37
  def loc_211 : location_info := LocationInfo file_0 94 2 94 11
  def loc_212 : location_info := LocationInfo file_0 94 2 94 6
  def loc_213 : location_info := LocationInfo file_0 94 2 94 3
  def loc_214 : location_info := LocationInfo file_0 94 2 94 3
  def loc_215 : location_info := LocationInfo file_0 94 9 94 10
  def loc_216 : location_info := LocationInfo file_0 93 26 93 37
  def loc_217 : location_info := LocationInfo file_0 93 28 93 35
  def loc_219 : location_info := LocationInfo file_0 93 2 93 37
  def loc_220 : location_info := LocationInfo file_0 93 5 93 24
  def loc_221 : location_info := LocationInfo file_0 93 5 93 6
  def loc_222 : location_info := LocationInfo file_0 93 5 93 6
  def loc_223 : location_info := LocationInfo file_0 93 10 93 24
  def loc_224 : location_info := LocationInfo file_0 92 18 92 50
  def loc_225 : location_info := LocationInfo file_0 92 18 92 28
  def loc_226 : location_info := LocationInfo file_0 92 18 92 28
  def loc_227 : location_info := LocationInfo file_0 92 29 92 30
  def loc_228 : location_info := LocationInfo file_0 92 29 92 30
  def loc_229 : location_info := LocationInfo file_0 92 32 92 49
  def loc_232 : location_info := LocationInfo file_0 91 2 91 6
  def loc_233 : location_info := LocationInfo file_0 91 2 91 3
  def loc_234 : location_info := LocationInfo file_0 91 2 91 3
  def loc_235 : location_info := LocationInfo file_0 91 9 91 10
  def loc_236 : location_info := LocationInfo file_0 90 26 90 37
  def loc_237 : location_info := LocationInfo file_0 90 28 90 35
  def loc_239 : location_info := LocationInfo file_0 90 2 90 37
  def loc_240 : location_info := LocationInfo file_0 90 5 90 24
  def loc_241 : location_info := LocationInfo file_0 90 5 90 6
  def loc_242 : location_info := LocationInfo file_0 90 5 90 6
  def loc_243 : location_info := LocationInfo file_0 90 10 90 24
  def loc_244 : location_info := LocationInfo file_0 89 18 89 50
  def loc_245 : location_info := LocationInfo file_0 89 18 89 28
  def loc_246 : location_info := LocationInfo file_0 89 18 89 28
  def loc_247 : location_info := LocationInfo file_0 89 29 89 30
  def loc_248 : location_info := LocationInfo file_0 89 29 89 30
  def loc_249 : location_info := LocationInfo file_0 89 32 89 49
  def loc_254 : location_info := LocationInfo file_0 102 2 102 40
  def loc_255 : location_info := LocationInfo file_0 103 2 103 15
  def loc_256 : location_info := LocationInfo file_0 104 2 104 33
  def loc_257 : location_info := LocationInfo file_0 105 2 105 18
  def loc_258 : location_info := LocationInfo file_0 106 2 106 13
  def loc_259 : location_info := LocationInfo file_0 106 9 106 12
  def loc_260 : location_info := LocationInfo file_0 106 9 106 12
  def loc_261 : location_info := LocationInfo file_0 105 2 105 11
  def loc_262 : location_info := LocationInfo file_0 105 2 105 3
  def loc_263 : location_info := LocationInfo file_0 105 2 105 3
  def loc_264 : location_info := LocationInfo file_0 105 2 105 18
  def loc_265 : location_info := LocationInfo file_0 105 2 105 18
  def loc_266 : location_info := LocationInfo file_0 105 2 105 11
  def loc_267 : location_info := LocationInfo file_0 105 2 105 3
  def loc_268 : location_info := LocationInfo file_0 105 2 105 3
  def loc_269 : location_info := LocationInfo file_0 105 15 105 17
  def loc_270 : location_info := LocationInfo file_0 105 15 105 17
  def loc_271 : location_info := LocationInfo file_0 104 23 104 32
  def loc_272 : location_info := LocationInfo file_0 104 23 104 32
  def loc_273 : location_info := LocationInfo file_0 104 23 104 24
  def loc_274 : location_info := LocationInfo file_0 104 23 104 24
  def loc_277 : location_info := LocationInfo file_0 103 2 103 8
  def loc_278 : location_info := LocationInfo file_0 103 2 103 3
  def loc_279 : location_info := LocationInfo file_0 103 2 103 3
  def loc_280 : location_info := LocationInfo file_0 103 2 103 15
  def loc_281 : location_info := LocationInfo file_0 103 2 103 15
  def loc_282 : location_info := LocationInfo file_0 103 2 103 8
  def loc_283 : location_info := LocationInfo file_0 103 2 103 3
  def loc_284 : location_info := LocationInfo file_0 103 2 103 3
  def loc_285 : location_info := LocationInfo file_0 103 12 103 14
  def loc_286 : location_info := LocationInfo file_0 103 12 103 14
  def loc_287 : location_info := LocationInfo file_0 102 18 102 40
  def loc_288 : location_info := LocationInfo file_0 102 25 102 39
  def loc_289 : location_info := LocationInfo file_0 102 2 102 40
  def loc_290 : location_info := LocationInfo file_0 102 5 102 16
  def loc_291 : location_info := LocationInfo file_0 102 5 102 7
  def loc_292 : location_info := LocationInfo file_0 102 5 102 7
  def loc_293 : location_info := LocationInfo file_0 102 10 102 16
  def loc_294 : location_info := LocationInfo file_0 102 10 102 16
  def loc_295 : location_info := LocationInfo file_0 102 10 102 11
  def loc_296 : location_info := LocationInfo file_0 102 10 102 11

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

  /- Definition of struct [mem_t]. -/
  def struct_mem_t : struct_layout := {
    sl_members := [
      (some "len", it_layout size_t),
      (some "buffer", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [xy]. -/
  def struct_xy : struct_layout := {
    sl_members := [
      (some "x", it_layout u8),
      (some "y", it_layout u8)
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

  /- Definition of function [alloc_1]. -/
  def impl_alloc_1 : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_36 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_36 ((LocInfoE loc_37 (use{IntOp size_t} (LocInfoE loc_38 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_39 (use{IntOp size_t} (LocInfoE loc_40 ((LocInfoE loc_41 (!{PtrOp} (LocInfoE loc_42 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_33 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_12 ;
        LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp size_t} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_31 (use{IntOp size_t} (LocInfoE loc_32 ("sz"))))) ;
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 ((LocInfoE loc_15 (use{PtrOp} (LocInfoE loc_16 ((LocInfoE loc_17 (!{PtrOp} (LocInfoE loc_18 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_19 (use{IntOp size_t} (LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("d")))) at{struct_mem_t} "len"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_33 ;
        Return (LocInfoE loc_34 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_12 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [alloc_2]. -/
  def impl_alloc_2 : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_70 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_70 ((LocInfoE loc_71 (use{IntOp size_t} (LocInfoE loc_72 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_73 (use{IntOp size_t} (LocInfoE loc_74 ((LocInfoE loc_75 (!{PtrOp} (LocInfoE loc_76 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_67 ;
          Goto "#2"
        else
        locinfo: loc_46 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_46 ;
        LocInfoE loc_57 ((LocInfoE loc_58 (!{PtrOp} (LocInfoE loc_59 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_60 ((LocInfoE loc_61 (use{IntOp size_t} (LocInfoE loc_62 ((LocInfoE loc_63 (!{PtrOp} (LocInfoE loc_64 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_65 (use{IntOp size_t} (LocInfoE loc_66 ("sz"))))) ;
        locinfo: loc_47 ;
        Return (LocInfoE loc_48 ((LocInfoE loc_49 (use{PtrOp} (LocInfoE loc_50 ((LocInfoE loc_51 (!{PtrOp} (LocInfoE loc_52 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_53 (use{IntOp size_t} (LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_56 ("d")))) at{struct_mem_t} "len"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_67 ;
        Return (LocInfoE loc_68 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_46 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [client_2]. -/
  def impl_client_2 (global_alloc_2 : loc): function := {
    f_args := [
      ("d", void*)
    ],
    f_local_vars := [
      ("s", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "s" <-{ PtrOp }
          LocInfoE loc_94 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_94 (Call (LocInfoE loc_96 (global_alloc_2)) [ LocInfoE loc_97 (use{PtrOp} (LocInfoE loc_98 ("d"))) ,
          LocInfoE loc_99 (i2v (layout_of struct_xy).ly_size size_t) ]))) ;
        locinfo: loc_90 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_90 ((LocInfoE loc_91 (use{PtrOp} (LocInfoE loc_92 ("s")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_93 (NULL)))
        then
        locinfo: loc_87 ;
          Goto "#2"
        else
        locinfo: loc_81 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_81 ;
        LocInfoE loc_82 ((LocInfoE loc_83 (!{PtrOp} (LocInfoE loc_84 ("s")))) at{struct_xy} "x") <-{ IntOp u8 }
          LocInfoE loc_85 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_85 (i2v 0 i32))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_87 ;
        Return (VOID)
      ]> (
      <[ "#3" :=
        locinfo: loc_81 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [alloc_2_alt]. -/
  def impl_alloc_2_alt : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_129 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_129 ((LocInfoE loc_130 (use{IntOp size_t} (LocInfoE loc_131 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_132 (use{IntOp size_t} (LocInfoE loc_133 ((LocInfoE loc_134 (!{PtrOp} (LocInfoE loc_135 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_126 ;
          Goto "#2"
        else
        locinfo: loc_105 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_105 ;
        LocInfoE loc_116 ((LocInfoE loc_117 (!{PtrOp} (LocInfoE loc_118 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_119 ((LocInfoE loc_120 (use{IntOp size_t} (LocInfoE loc_121 ((LocInfoE loc_122 (!{PtrOp} (LocInfoE loc_123 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_124 (use{IntOp size_t} (LocInfoE loc_125 ("sz"))))) ;
        locinfo: loc_106 ;
        Return (LocInfoE loc_107 ((LocInfoE loc_108 (use{PtrOp} (LocInfoE loc_109 ((LocInfoE loc_110 (!{PtrOp} (LocInfoE loc_111 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_112 (use{IntOp size_t} (LocInfoE loc_113 ((LocInfoE loc_114 (!{PtrOp} (LocInfoE loc_115 ("d")))) at{struct_mem_t} "len"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_126 ;
        Return (LocInfoE loc_127 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_105 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [alloc_3]. -/
  def impl_alloc_3 : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_163 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_163 ((LocInfoE loc_164 (use{IntOp size_t} (LocInfoE loc_165 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_166 (use{IntOp size_t} (LocInfoE loc_167 ((LocInfoE loc_168 (!{PtrOp} (LocInfoE loc_169 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_160 ;
          Goto "#2"
        else
        locinfo: loc_139 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_139 ;
        LocInfoE loc_150 ((LocInfoE loc_151 (!{PtrOp} (LocInfoE loc_152 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_153 ((LocInfoE loc_154 (use{IntOp size_t} (LocInfoE loc_155 ((LocInfoE loc_156 (!{PtrOp} (LocInfoE loc_157 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_158 (use{IntOp size_t} (LocInfoE loc_159 ("sz"))))) ;
        locinfo: loc_140 ;
        Return (LocInfoE loc_141 ((LocInfoE loc_142 (use{PtrOp} (LocInfoE loc_143 ((LocInfoE loc_144 (!{PtrOp} (LocInfoE loc_145 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_146 (use{IntOp size_t} (LocInfoE loc_147 ((LocInfoE loc_148 (!{PtrOp} (LocInfoE loc_149 ("d")))) at{struct_mem_t} "len"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_160 ;
        Return (LocInfoE loc_161 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_139 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [alloc_full]. -/
  def impl_alloc_full : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_197 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_197 ((LocInfoE loc_198 (use{IntOp size_t} (LocInfoE loc_199 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_200 (use{IntOp size_t} (LocInfoE loc_201 ((LocInfoE loc_202 (!{PtrOp} (LocInfoE loc_203 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_194 ;
          Goto "#2"
        else
        locinfo: loc_173 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_173 ;
        LocInfoE loc_184 ((LocInfoE loc_185 (!{PtrOp} (LocInfoE loc_186 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_187 ((LocInfoE loc_188 (use{IntOp size_t} (LocInfoE loc_189 ((LocInfoE loc_190 (!{PtrOp} (LocInfoE loc_191 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_192 (use{IntOp size_t} (LocInfoE loc_193 ("sz"))))) ;
        locinfo: loc_174 ;
        Return (LocInfoE loc_175 ((LocInfoE loc_176 (use{PtrOp} (LocInfoE loc_177 ((LocInfoE loc_178 (!{PtrOp} (LocInfoE loc_179 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_180 (use{IntOp size_t} (LocInfoE loc_181 ((LocInfoE loc_182 (!{PtrOp} (LocInfoE loc_183 ("d")))) at{struct_mem_t} "len"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_194 ;
        Return (LocInfoE loc_195 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_173 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [client_full]. -/
  def impl_client_full (global_alloc_full : loc): function := {
    f_args := [
      ("d", void*)
    ],
    f_local_vars := [
      ("s", void*),
      ("t", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "s" <-{ PtrOp }
          LocInfoE loc_244 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_244 (Call (LocInfoE loc_246 (global_alloc_full)) [ LocInfoE loc_247 (use{PtrOp} (LocInfoE loc_248 ("d"))) ,
          LocInfoE loc_249 (i2v (layout_of struct_xy).ly_size size_t) ]))) ;
        locinfo: loc_240 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_240 ((LocInfoE loc_241 (use{PtrOp} (LocInfoE loc_242 ("s")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_243 (NULL)))
        then
        locinfo: loc_237 ;
          Goto "#5"
        else
        locinfo: loc_208 ;
          Goto "#6"
      ]> (
      <[ "#1" :=
        locinfo: loc_208 ;
        LocInfoE loc_232 ((LocInfoE loc_233 (!{PtrOp} (LocInfoE loc_234 ("s")))) at{struct_xy} "x") <-{ IntOp u8 }
          LocInfoE loc_235 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_235 (i2v 0 i32))) ;
        "t" <-{ PtrOp }
          LocInfoE loc_224 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_224 (Call (LocInfoE loc_226 (global_alloc_full)) [ LocInfoE loc_227 (use{PtrOp} (LocInfoE loc_228 ("d"))) ,
          LocInfoE loc_229 (i2v (layout_of struct_xy).ly_size size_t) ]))) ;
        locinfo: loc_220 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_220 ((LocInfoE loc_221 (use{PtrOp} (LocInfoE loc_222 ("t")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_223 (NULL)))
        then
        locinfo: loc_217 ;
          Goto "#3"
        else
        locinfo: loc_211 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_211 ;
        LocInfoE loc_212 ((LocInfoE loc_213 (!{PtrOp} (LocInfoE loc_214 ("t")))) at{struct_xy} "x") <-{ IntOp u8 }
          LocInfoE loc_215 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_215 (i2v 0 i32))) ;
        Return (VOID)
      ]> (
      <[ "#3" :=
        locinfo: loc_217 ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_211 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_237 ;
        Return (VOID)
      ]> (
      <[ "#6" :=
        locinfo: loc_208 ;
        Goto "#1"
      ]> ∅))))))
    )
  }

  /- Definition of function [alloc_from_start]. -/
  def impl_alloc_from_start : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
      ("res", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_290 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_290 ((LocInfoE loc_291 (use{IntOp size_t} (LocInfoE loc_292 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_293 (use{IntOp size_t} (LocInfoE loc_294 ((LocInfoE loc_295 (!{PtrOp} (LocInfoE loc_296 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_287 ;
          Goto "#2"
        else
        locinfo: loc_255 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_255 ;
        LocInfoE loc_277 ((LocInfoE loc_278 (!{PtrOp} (LocInfoE loc_279 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_280 ((LocInfoE loc_281 (use{IntOp size_t} (LocInfoE loc_282 ((LocInfoE loc_283 (!{PtrOp} (LocInfoE loc_284 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_285 (use{IntOp size_t} (LocInfoE loc_286 ("sz"))))) ;
        "res" <-{ PtrOp }
          LocInfoE loc_271 (use{PtrOp} (LocInfoE loc_272 ((LocInfoE loc_273 (!{PtrOp} (LocInfoE loc_274 ("d")))) at{struct_mem_t} "buffer"))) ;
        locinfo: loc_257 ;
        LocInfoE loc_261 ((LocInfoE loc_262 (!{PtrOp} (LocInfoE loc_263 ("d")))) at{struct_mem_t} "buffer") <-{ PtrOp }
          LocInfoE loc_264 ((LocInfoE loc_265 (use{PtrOp} (LocInfoE loc_266 ((LocInfoE loc_267 (!{PtrOp} (LocInfoE loc_268 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_269 (use{IntOp size_t} (LocInfoE loc_270 ("sz"))))) ;
        locinfo: loc_258 ;
        Return (LocInfoE loc_259 (use{PtrOp} (LocInfoE loc_260 ("res"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_287 ;
        Return (LocInfoE loc_288 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_255 ;
        Goto "#1"
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.examples.talk_demo_alloc_full.generated_code
