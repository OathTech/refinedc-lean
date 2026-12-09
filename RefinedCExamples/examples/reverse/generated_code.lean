import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.reverse.generated_code
/- Generated from [examples/reverse.c]. -/
section code
  def file_0 : String := "examples/reverse.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 28 4 28 26
  def loc_12 : location_info := LocationInfo file_0 28 11 28 25
  def loc_15 : location_info := LocationInfo file_0 35 4 35 19
  def loc_16 : location_info := LocationInfo file_0 36 4 36 19
  def loc_17 : location_info := LocationInfo file_0 37 4 37 16
  def loc_18 : location_info := LocationInfo file_0 37 11 37 15
  def loc_19 : location_info := LocationInfo file_0 37 11 37 15
  def loc_20 : location_info := LocationInfo file_0 36 4 36 14
  def loc_21 : location_info := LocationInfo file_0 36 4 36 8
  def loc_22 : location_info := LocationInfo file_0 36 4 36 8
  def loc_23 : location_info := LocationInfo file_0 36 17 36 18
  def loc_24 : location_info := LocationInfo file_0 36 17 36 18
  def loc_25 : location_info := LocationInfo file_0 35 4 35 14
  def loc_26 : location_info := LocationInfo file_0 35 4 35 8
  def loc_27 : location_info := LocationInfo file_0 35 4 35 8
  def loc_28 : location_info := LocationInfo file_0 35 17 35 18
  def loc_29 : location_info := LocationInfo file_0 35 17 35 18
  def loc_32 : location_info := LocationInfo file_0 45 2 47 3
  def loc_33 : location_info := LocationInfo file_0 48 2 48 25
  def loc_34 : location_info := LocationInfo file_0 49 2 49 18
  def loc_35 : location_info := LocationInfo file_0 50 2 50 13
  def loc_36 : location_info := LocationInfo file_0 50 9 50 12
  def loc_37 : location_info := LocationInfo file_0 50 9 50 12
  def loc_38 : location_info := LocationInfo file_0 49 2 49 4
  def loc_39 : location_info := LocationInfo file_0 49 3 49 4
  def loc_40 : location_info := LocationInfo file_0 49 3 49 4
  def loc_41 : location_info := LocationInfo file_0 49 7 49 17
  def loc_42 : location_info := LocationInfo file_0 49 7 49 17
  def loc_43 : location_info := LocationInfo file_0 49 7 49 11
  def loc_44 : location_info := LocationInfo file_0 49 7 49 11
  def loc_45 : location_info := LocationInfo file_0 49 9 49 10
  def loc_46 : location_info := LocationInfo file_0 49 9 49 10
  def loc_47 : location_info := LocationInfo file_0 48 14 48 24
  def loc_48 : location_info := LocationInfo file_0 48 14 48 24
  def loc_49 : location_info := LocationInfo file_0 48 14 48 18
  def loc_50 : location_info := LocationInfo file_0 48 14 48 18
  def loc_51 : location_info := LocationInfo file_0 48 16 48 17
  def loc_52 : location_info := LocationInfo file_0 48 16 48 17
  def loc_55 : location_info := LocationInfo file_0 45 28 47 3
  def loc_56 : location_info := LocationInfo file_0 46 6 46 28
  def loc_57 : location_info := LocationInfo file_0 46 13 46 27
  def loc_58 : location_info := LocationInfo file_0 45 2 47 3
  def loc_59 : location_info := LocationInfo file_0 45 6 45 26
  def loc_60 : location_info := LocationInfo file_0 45 6 45 8
  def loc_61 : location_info := LocationInfo file_0 45 6 45 8
  def loc_62 : location_info := LocationInfo file_0 45 7 45 8
  def loc_63 : location_info := LocationInfo file_0 45 7 45 8
  def loc_64 : location_info := LocationInfo file_0 45 12 45 26
  def loc_67 : location_info := LocationInfo file_0 60 2 62 3
  def loc_68 : location_info := LocationInfo file_0 63 2 63 28
  def loc_69 : location_info := LocationInfo file_0 64 2 66 3
  def loc_70 : location_info := LocationInfo file_0 67 2 67 36
  def loc_71 : location_info := LocationInfo file_0 67 9 67 35
  def loc_72 : location_info := LocationInfo file_0 67 9 67 19
  def loc_73 : location_info := LocationInfo file_0 67 9 67 19
  def loc_74 : location_info := LocationInfo file_0 67 20 67 31
  def loc_75 : location_info := LocationInfo file_0 67 21 67 31
  def loc_76 : location_info := LocationInfo file_0 67 21 67 25
  def loc_77 : location_info := LocationInfo file_0 67 21 67 25
  def loc_78 : location_info := LocationInfo file_0 67 23 67 24
  def loc_79 : location_info := LocationInfo file_0 67 23 67 24
  def loc_80 : location_info := LocationInfo file_0 67 33 67 34
  def loc_81 : location_info := LocationInfo file_0 67 33 67 34
  def loc_82 : location_info := LocationInfo file_0 64 18 66 3
  def loc_83 : location_info := LocationInfo file_0 65 6 65 15
  def loc_84 : location_info := LocationInfo file_0 65 13 65 14
  def loc_85 : location_info := LocationInfo file_0 64 2 66 3
  def loc_86 : location_info := LocationInfo file_0 64 6 64 16
  def loc_87 : location_info := LocationInfo file_0 64 6 64 11
  def loc_88 : location_info := LocationInfo file_0 64 6 64 11
  def loc_89 : location_info := LocationInfo file_0 64 7 64 11
  def loc_90 : location_info := LocationInfo file_0 64 7 64 11
  def loc_91 : location_info := LocationInfo file_0 64 15 64 16
  def loc_92 : location_info := LocationInfo file_0 64 15 64 16
  def loc_93 : location_info := LocationInfo file_0 63 17 63 27
  def loc_94 : location_info := LocationInfo file_0 63 17 63 27
  def loc_95 : location_info := LocationInfo file_0 63 17 63 21
  def loc_96 : location_info := LocationInfo file_0 63 17 63 21
  def loc_97 : location_info := LocationInfo file_0 63 19 63 20
  def loc_98 : location_info := LocationInfo file_0 63 19 63 20
  def loc_101 : location_info := LocationInfo file_0 60 28 62 3
  def loc_102 : location_info := LocationInfo file_0 61 6 61 15
  def loc_103 : location_info := LocationInfo file_0 61 13 61 14
  def loc_104 : location_info := LocationInfo file_0 60 2 62 3
  def loc_105 : location_info := LocationInfo file_0 60 6 60 26
  def loc_106 : location_info := LocationInfo file_0 60 6 60 8
  def loc_107 : location_info := LocationInfo file_0 60 6 60 8
  def loc_108 : location_info := LocationInfo file_0 60 7 60 8
  def loc_109 : location_info := LocationInfo file_0 60 7 60 8
  def loc_110 : location_info := LocationInfo file_0 60 12 60 26
  def loc_113 : location_info := LocationInfo file_0 77 4 77 23
  def loc_114 : location_info := LocationInfo file_0 83 4 92 5
  def loc_115 : location_info := LocationInfo file_0 93 4 93 13
  def loc_116 : location_info := LocationInfo file_0 93 11 93 12
  def loc_117 : location_info := LocationInfo file_0 83 35 92 5
  def loc_118 : location_info := LocationInfo file_0 84 8 84 27
  def loc_119 : location_info := LocationInfo file_0 86 8 86 33
  def loc_120 : location_info := LocationInfo file_0 87 8 89 9
  def loc_121 : location_info := LocationInfo file_0 91 8 91 26
  def loc_122 : location_info := LocationInfo file_0 91 8 91 12
  def loc_123 : location_info := LocationInfo file_0 91 15 91 25
  def loc_124 : location_info := LocationInfo file_0 91 16 91 25
  def loc_125 : location_info := LocationInfo file_0 91 16 91 19
  def loc_126 : location_info := LocationInfo file_0 91 16 91 19
  def loc_127 : location_info := LocationInfo file_0 87 23 89 9
  def loc_128 : location_info := LocationInfo file_0 88 12 88 21
  def loc_129 : location_info := LocationInfo file_0 88 19 88 20
  def loc_130 : location_info := LocationInfo file_0 87 8 89 9
  def loc_131 : location_info := LocationInfo file_0 87 11 87 21
  def loc_132 : location_info := LocationInfo file_0 87 11 87 16
  def loc_133 : location_info := LocationInfo file_0 87 11 87 16
  def loc_134 : location_info := LocationInfo file_0 87 12 87 16
  def loc_135 : location_info := LocationInfo file_0 87 12 87 16
  def loc_136 : location_info := LocationInfo file_0 87 20 87 21
  def loc_137 : location_info := LocationInfo file_0 87 20 87 21
  def loc_138 : location_info := LocationInfo file_0 86 23 86 32
  def loc_139 : location_info := LocationInfo file_0 86 23 86 32
  def loc_140 : location_info := LocationInfo file_0 86 23 86 26
  def loc_141 : location_info := LocationInfo file_0 86 23 86 26
  def loc_144 : location_info := LocationInfo file_0 84 21 84 26
  def loc_145 : location_info := LocationInfo file_0 84 21 84 26
  def loc_146 : location_info := LocationInfo file_0 84 22 84 26
  def loc_147 : location_info := LocationInfo file_0 84 22 84 26
  def loc_150 : location_info := LocationInfo file_0 83 10 83 33
  def loc_151 : location_info := LocationInfo file_0 83 10 83 15
  def loc_152 : location_info := LocationInfo file_0 83 10 83 15
  def loc_153 : location_info := LocationInfo file_0 83 11 83 15
  def loc_154 : location_info := LocationInfo file_0 83 11 83 15
  def loc_155 : location_info := LocationInfo file_0 83 19 83 33
  def loc_156 : location_info := LocationInfo file_0 77 19 77 22
  def loc_157 : location_info := LocationInfo file_0 77 20 77 22
  def loc_158 : location_info := LocationInfo file_0 77 21 77 22
  def loc_159 : location_info := LocationInfo file_0 77 21 77 22
  def loc_164 : location_info := LocationInfo file_0 98 4 98 41
  def loc_165 : location_info := LocationInfo file_0 99 4 99 17
  def loc_166 : location_info := LocationInfo file_0 99 18 99 34
  def loc_167 : location_info := LocationInfo file_0 99 35 99 47
  def loc_168 : location_info := LocationInfo file_0 100 4 100 25
  def loc_169 : location_info := LocationInfo file_0 101 4 101 19
  def loc_170 : location_info := LocationInfo file_0 102 4 102 45
  def loc_171 : location_info := LocationInfo file_0 103 4 103 19
  def loc_172 : location_info := LocationInfo file_0 104 4 104 45
  def loc_173 : location_info := LocationInfo file_0 105 4 105 24
  def loc_174 : location_info := LocationInfo file_0 106 4 106 28
  def loc_175 : location_info := LocationInfo file_0 107 4 107 25
  def loc_176 : location_info := LocationInfo file_0 111 4 111 13
  def loc_177 : location_info := LocationInfo file_0 111 12 111 13
  def loc_178 : location_info := LocationInfo file_0 111 10 111 11
  def loc_179 : location_info := LocationInfo file_0 107 11 107 23
  def loc_180 : location_info := LocationInfo file_0 107 11 107 18
  def loc_181 : location_info := LocationInfo file_0 107 11 107 18
  def loc_182 : location_info := LocationInfo file_0 107 12 107 18
  def loc_183 : location_info := LocationInfo file_0 107 12 107 18
  def loc_184 : location_info := LocationInfo file_0 107 22 107 23
  def loc_185 : location_info := LocationInfo file_0 106 4 106 10
  def loc_186 : location_info := LocationInfo file_0 106 13 106 27
  def loc_187 : location_info := LocationInfo file_0 106 13 106 16
  def loc_188 : location_info := LocationInfo file_0 106 13 106 16
  def loc_189 : location_info := LocationInfo file_0 106 17 106 26
  def loc_190 : location_info := LocationInfo file_0 106 18 106 26
  def loc_191 : location_info := LocationInfo file_0 106 19 106 26
  def loc_192 : location_info := LocationInfo file_0 106 19 106 26
  def loc_193 : location_info := LocationInfo file_0 106 20 106 26
  def loc_194 : location_info := LocationInfo file_0 106 20 106 26
  def loc_195 : location_info := LocationInfo file_0 105 4 105 10
  def loc_196 : location_info := LocationInfo file_0 105 13 105 23
  def loc_197 : location_info := LocationInfo file_0 105 13 105 16
  def loc_198 : location_info := LocationInfo file_0 105 13 105 16
  def loc_199 : location_info := LocationInfo file_0 105 17 105 22
  def loc_200 : location_info := LocationInfo file_0 105 18 105 22
  def loc_201 : location_info := LocationInfo file_0 104 4 104 8
  def loc_202 : location_info := LocationInfo file_0 104 11 104 44
  def loc_203 : location_info := LocationInfo file_0 104 11 104 15
  def loc_204 : location_info := LocationInfo file_0 104 11 104 15
  def loc_205 : location_info := LocationInfo file_0 104 16 104 20
  def loc_206 : location_info := LocationInfo file_0 104 16 104 20
  def loc_207 : location_info := LocationInfo file_0 104 22 104 29
  def loc_208 : location_info := LocationInfo file_0 104 23 104 29
  def loc_209 : location_info := LocationInfo file_0 104 31 104 43
  def loc_210 : location_info := LocationInfo file_0 104 32 104 43
  def loc_211 : location_info := LocationInfo file_0 103 4 103 10
  def loc_212 : location_info := LocationInfo file_0 103 13 103 18
  def loc_213 : location_info := LocationInfo file_0 103 14 103 18
  def loc_214 : location_info := LocationInfo file_0 102 4 102 8
  def loc_215 : location_info := LocationInfo file_0 102 11 102 44
  def loc_216 : location_info := LocationInfo file_0 102 11 102 15
  def loc_217 : location_info := LocationInfo file_0 102 11 102 15
  def loc_218 : location_info := LocationInfo file_0 102 16 102 20
  def loc_219 : location_info := LocationInfo file_0 102 16 102 20
  def loc_220 : location_info := LocationInfo file_0 102 22 102 29
  def loc_221 : location_info := LocationInfo file_0 102 23 102 29
  def loc_222 : location_info := LocationInfo file_0 102 31 102 43
  def loc_223 : location_info := LocationInfo file_0 102 32 102 43
  def loc_224 : location_info := LocationInfo file_0 101 17 101 18
  def loc_227 : location_info := LocationInfo file_0 100 18 100 24
  def loc_228 : location_info := LocationInfo file_0 100 18 100 22
  def loc_229 : location_info := LocationInfo file_0 100 18 100 22
  def loc_234 : location_info := LocationInfo file_0 119 2 119 25
  def loc_235 : location_info := LocationInfo file_0 120 2 120 21
  def loc_236 : location_info := LocationInfo file_0 121 2 121 8
  def loc_237 : location_info := LocationInfo file_0 125 2 130 3
  def loc_238 : location_info := LocationInfo file_0 131 2 131 11
  def loc_239 : location_info := LocationInfo file_0 131 9 131 10
  def loc_240 : location_info := LocationInfo file_0 131 9 131 10
  def loc_241 : location_info := LocationInfo file_0 125 30 130 3
  def loc_242 : location_info := LocationInfo file_0 126 4 126 16
  def loc_243 : location_info := LocationInfo file_0 127 4 127 16
  def loc_244 : location_info := LocationInfo file_0 128 4 128 10
  def loc_245 : location_info := LocationInfo file_0 129 4 129 10
  def loc_246 : location_info := LocationInfo file_0 129 4 129 5
  def loc_247 : location_info := LocationInfo file_0 129 8 129 9
  def loc_248 : location_info := LocationInfo file_0 129 8 129 9
  def loc_249 : location_info := LocationInfo file_0 128 4 128 5
  def loc_250 : location_info := LocationInfo file_0 128 8 128 9
  def loc_251 : location_info := LocationInfo file_0 128 8 128 9
  def loc_252 : location_info := LocationInfo file_0 127 4 127 11
  def loc_253 : location_info := LocationInfo file_0 127 4 127 5
  def loc_254 : location_info := LocationInfo file_0 127 4 127 5
  def loc_255 : location_info := LocationInfo file_0 127 14 127 15
  def loc_256 : location_info := LocationInfo file_0 127 14 127 15
  def loc_257 : location_info := LocationInfo file_0 126 4 126 5
  def loc_258 : location_info := LocationInfo file_0 126 8 126 15
  def loc_259 : location_info := LocationInfo file_0 126 8 126 15
  def loc_260 : location_info := LocationInfo file_0 126 8 126 9
  def loc_261 : location_info := LocationInfo file_0 126 8 126 9
  def loc_262 : location_info := LocationInfo file_0 125 9 125 28
  def loc_263 : location_info := LocationInfo file_0 125 9 125 10
  def loc_264 : location_info := LocationInfo file_0 125 9 125 10
  def loc_265 : location_info := LocationInfo file_0 125 14 125 28
  def loc_266 : location_info := LocationInfo file_0 121 2 121 3
  def loc_267 : location_info := LocationInfo file_0 121 6 121 7
  def loc_268 : location_info := LocationInfo file_0 121 6 121 7
  def loc_269 : location_info := LocationInfo file_0 120 2 120 3
  def loc_270 : location_info := LocationInfo file_0 120 6 120 20
  def loc_273 : location_info := LocationInfo file_0 139 2 139 26
  def loc_274 : location_info := LocationInfo file_0 144 2 148 3
  def loc_275 : location_info := LocationInfo file_0 149 2 149 11
  def loc_276 : location_info := LocationInfo file_0 149 9 149 10
  def loc_277 : location_info := LocationInfo file_0 149 9 149 10
  def loc_278 : location_info := LocationInfo file_0 144 34 148 3
  def loc_279 : location_info := LocationInfo file_0 145 6 145 31
  def loc_280 : location_info := LocationInfo file_0 147 6 147 24
  def loc_281 : location_info := LocationInfo file_0 147 6 147 10
  def loc_282 : location_info := LocationInfo file_0 147 13 147 23
  def loc_283 : location_info := LocationInfo file_0 147 14 147 23
  def loc_284 : location_info := LocationInfo file_0 147 14 147 17
  def loc_285 : location_info := LocationInfo file_0 147 14 147 17
  def loc_286 : location_info := LocationInfo file_0 145 25 145 30
  def loc_287 : location_info := LocationInfo file_0 145 25 145 30
  def loc_288 : location_info := LocationInfo file_0 145 26 145 30
  def loc_289 : location_info := LocationInfo file_0 145 26 145 30
  def loc_292 : location_info := LocationInfo file_0 144 9 144 32
  def loc_293 : location_info := LocationInfo file_0 144 9 144 14
  def loc_294 : location_info := LocationInfo file_0 144 9 144 14
  def loc_295 : location_info := LocationInfo file_0 144 10 144 14
  def loc_296 : location_info := LocationInfo file_0 144 10 144 14
  def loc_297 : location_info := LocationInfo file_0 144 18 144 32
  def loc_298 : location_info := LocationInfo file_0 139 23 139 25
  def loc_299 : location_info := LocationInfo file_0 139 24 139 25

  /- Definition of struct [__cerbty_unnamed_tag_37]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_37 : struct_layout := {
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

  /- Definition of function [push]. -/
  def impl_push : function := {
    f_args := [
      ("p", void*),
      ("e", void*),
      ("node", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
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
      ]> ∅
    )
  }

  /- Definition of function [pop]. -/
  def impl_pop : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_59 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_59 ((LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_62 (!{PtrOp} (LocInfoE loc_63 ("p")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_64 (NULL)))
        then
        locinfo: loc_56 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "ret" <-{ PtrOp }
          LocInfoE loc_47 (use{PtrOp} (LocInfoE loc_48 ((LocInfoE loc_49 (!{PtrOp} (LocInfoE loc_51 (!{PtrOp} (LocInfoE loc_52 ("p")))))) at{struct_list} "head"))) ;
        locinfo: loc_34 ;
        LocInfoE loc_39 (!{PtrOp} (LocInfoE loc_40 ("p"))) <-{ PtrOp }
          LocInfoE loc_41 (use{PtrOp} (LocInfoE loc_42 ((LocInfoE loc_43 (!{PtrOp} (LocInfoE loc_45 (!{PtrOp} (LocInfoE loc_46 ("p")))))) at{struct_list} "tail"))) ;
        locinfo: loc_35 ;
        Return (LocInfoE loc_36 (use{PtrOp} (LocInfoE loc_37 ("ret"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_56 ;
        Return (LocInfoE loc_57 (NULL))
      ]> (
      <[ "#3" :=
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [member_rec]. -/
  def impl_member_rec (global_member_rec : loc): function := {
    f_args := [
      ("p", void*),
      ("k", it_layout size_t)
    ],
    f_local_vars := [
      ("head", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_105 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_105 ((LocInfoE loc_106 (use{PtrOp} (LocInfoE loc_108 (!{PtrOp} (LocInfoE loc_109 ("p")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_110 (NULL)))
        then
        locinfo: loc_102 ;
          Goto "#5"
        else
        Goto "#6"
      ]> (
      <[ "#1" :=
        "head" <-{ PtrOp }
          LocInfoE loc_93 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_93 (use{PtrOp} (LocInfoE loc_94 ((LocInfoE loc_95 (!{PtrOp} (LocInfoE loc_97 (!{PtrOp} (LocInfoE loc_98 ("p")))))) at{struct_list} "head"))))) ;
        locinfo: loc_86 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp size_t} (LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("head")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_91 (use{IntOp size_t} (LocInfoE loc_92 ("k")))))
        then
        locinfo: loc_83 ;
          Goto "#3"
        else
        locinfo: loc_70 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_70 ;
        Return (LocInfoE loc_71 (Call (LocInfoE loc_73 (global_member_rec)) [ LocInfoE loc_74 (&(LocInfoE loc_75 ((LocInfoE loc_76 (!{PtrOp} (LocInfoE loc_78 (!{PtrOp} (LocInfoE loc_79 ("p")))))) at{struct_list} "tail"))) ,
               LocInfoE loc_80 (use{IntOp size_t} (LocInfoE loc_81 ("k"))) ]))
      ]> (
      <[ "#3" :=
        locinfo: loc_83 ;
        Return (LocInfoE loc_84 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_84 (i2v 1 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_70 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_102 ;
        Return (LocInfoE loc_103 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_103 (i2v 0 i32))))
      ]> (
      <[ "#6" :=
        Goto "#1"
      ]> ∅))))))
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
          LocInfoE loc_156 (&(LocInfoE loc_158 (!{PtrOp} (LocInfoE loc_159 ("p"))))) ;
        locinfo: loc_114 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_150 ;
        if{IntOp i32, none}: LocInfoE loc_150 ((LocInfoE loc_151 (use{PtrOp} (LocInfoE loc_153 (!{PtrOp} (LocInfoE loc_154 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_155 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_115 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_144 (use{PtrOp} (LocInfoE loc_146 (!{PtrOp} (LocInfoE loc_147 ("prev"))))) ;
        "head" <-{ PtrOp }
          LocInfoE loc_138 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_138 (use{PtrOp} (LocInfoE loc_139 ((LocInfoE loc_140 (!{PtrOp} (LocInfoE loc_141 ("cur")))) at{struct_list} "head"))))) ;
        locinfo: loc_131 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_131 ((LocInfoE loc_132 (use{IntOp size_t} (LocInfoE loc_134 (!{PtrOp} (LocInfoE loc_135 ("head")))))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_136 (use{IntOp size_t} (LocInfoE loc_137 ("k")))))
        then
        locinfo: loc_128 ;
          Goto "#5"
        else
        locinfo: loc_121 ;
          Goto "#6"
      ]> (
      <[ "#3" :=
        locinfo: loc_115 ;
        Return (LocInfoE loc_116 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_116 (i2v 0 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_121 ;
        LocInfoE loc_122 ("prev") <-{ PtrOp }
          LocInfoE loc_123 (&(LocInfoE loc_124 ((LocInfoE loc_125 (!{PtrOp} (LocInfoE loc_126 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_114 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_128 ;
        Return (LocInfoE loc_129 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_129 (i2v 1 i32))))
      ]> (
      <[ "#6" :=
        locinfo: loc_121 ;
        Goto "#4"
      ]> ∅))))))
    )
  }

  /- Definition of function [test]. -/
  def impl_test (global_init global_pop global_push : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("list", void*),
      ("local1", it_layout i32),
      ("local1_node", layout_of struct_list),
      ("local3", void*),
      ("local2", void*),
      ("local4", void*),
      ("local2_node", layout_of struct_list)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "list" <-{ PtrOp }
          LocInfoE loc_227 (Call (LocInfoE loc_229 (global_init)) [  ]) ;
        "local1" <-{ IntOp i32 } LocInfoE loc_224 (i2v 0 i32) ;
        locinfo: loc_170 ;
        LocInfoE loc_214 ("list") <-{ PtrOp }
          LocInfoE loc_215 (Call (LocInfoE loc_217 (global_push)) [ LocInfoE loc_218 (use{PtrOp} (LocInfoE loc_219 ("list"))) ,
          LocInfoE loc_220 (&(LocInfoE loc_221 ("local1"))) ,
          LocInfoE loc_222 (&(LocInfoE loc_223 ("local1_node"))) ]) ;
        locinfo: loc_171 ;
        LocInfoE loc_211 ("local2") <-{ PtrOp }
          LocInfoE loc_212 (&(LocInfoE loc_213 ("list"))) ;
        locinfo: loc_172 ;
        LocInfoE loc_201 ("list") <-{ PtrOp }
          LocInfoE loc_202 (Call (LocInfoE loc_204 (global_push)) [ LocInfoE loc_205 (use{PtrOp} (LocInfoE loc_206 ("list"))) ,
          LocInfoE loc_207 (&(LocInfoE loc_208 ("local2"))) ,
          LocInfoE loc_209 (&(LocInfoE loc_210 ("local2_node"))) ]) ;
        locinfo: loc_173 ;
        LocInfoE loc_195 ("local3") <-{ PtrOp }
          LocInfoE loc_196 (Call (LocInfoE loc_198 (global_pop)) [ LocInfoE loc_199 (&(LocInfoE loc_200 ("list"))) ]) ;
        locinfo: loc_174 ;
        LocInfoE loc_185 ("local4") <-{ PtrOp }
          LocInfoE loc_186 (Call (LocInfoE loc_188 (global_pop)) [ LocInfoE loc_189 (&(LocInfoE loc_191 (!{PtrOp} (LocInfoE loc_193 (!{PtrOp} (LocInfoE loc_194 ("local3"))))))) ]) ;
        locinfo: loc_175 ;
        assert{IntOp i32}: (LocInfoE loc_179 ((LocInfoE loc_180 (use{IntOp i32} (LocInfoE loc_182 (!{PtrOp} (LocInfoE loc_183 ("local4")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_184 (i2v 0 i32)))) ;
        locinfo: loc_176 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_178 ;
        if{IntOp i32, none}: LocInfoE loc_178 (i2v 1 i32)
        then
        locinfo: loc_176 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_176 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> ∅)))
    )
  }

  /- Definition of function [reverse]. -/
  def impl_reverse : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("v", void*),
      ("w", void*),
      ("t", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_235 ;
        LocInfoE loc_269 ("w") <-{ PtrOp } LocInfoE loc_270 (NULL) ;
        locinfo: loc_236 ;
        LocInfoE loc_266 ("v") <-{ PtrOp }
          LocInfoE loc_267 (use{PtrOp} (LocInfoE loc_268 ("p"))) ;
        locinfo: loc_237 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_262 ;
        if{IntOp i32, none}: LocInfoE loc_262 ((LocInfoE loc_263 (use{PtrOp} (LocInfoE loc_264 ("v")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_265 (NULL)))
        then
        locinfo: loc_242 ;
          Goto "#2"
        else
        locinfo: loc_238 ;
          Goto "#3"
      ]> (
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
      ]> (
      <[ "#3" :=
        locinfo: loc_238 ;
        Return (LocInfoE loc_239 (use{PtrOp} (LocInfoE loc_240 ("w"))))
      ]> ∅)))
    )
  }

  /- Definition of function [forward]. -/
  def impl_forward : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("prev", void*),
      ("cur", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "prev" <-{ PtrOp } LocInfoE loc_298 (&(LocInfoE loc_299 ("p"))) ;
        locinfo: loc_274 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_292 ;
        if{IntOp i32, none}: LocInfoE loc_292 ((LocInfoE loc_293 (use{PtrOp} (LocInfoE loc_295 (!{PtrOp} (LocInfoE loc_296 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_297 (NULL)))
        then
        Goto "#2"
        else
        locinfo: loc_275 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_286 (use{PtrOp} (LocInfoE loc_288 (!{PtrOp} (LocInfoE loc_289 ("prev"))))) ;
        locinfo: loc_280 ;
        LocInfoE loc_281 ("prev") <-{ PtrOp }
          LocInfoE loc_282 (&(LocInfoE loc_283 ((LocInfoE loc_284 (!{PtrOp} (LocInfoE loc_285 ("cur")))) at{struct_list} "tail"))) ;
        locinfo: loc_274 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_275 ;
        Return (LocInfoE loc_276 (use{PtrOp} (LocInfoE loc_277 ("p"))))
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.examples.reverse.generated_code
