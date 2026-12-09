import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.queue.generated_code
/- Generated from [examples/queue.c]. -/
section code
  def file_0 : String := "include/assume.h"
  def file_1 : String := "examples/queue.c"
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
  def loc_41 : location_info := LocationInfo file_1 31 2 31 48
  def loc_42 : location_info := LocationInfo file_1 32 2 32 31
  def loc_43 : location_info := LocationInfo file_1 33 2 33 29
  def loc_44 : location_info := LocationInfo file_1 34 2 34 15
  def loc_45 : location_info := LocationInfo file_1 34 9 34 14
  def loc_46 : location_info := LocationInfo file_1 34 9 34 14
  def loc_47 : location_info := LocationInfo file_1 33 2 33 13
  def loc_48 : location_info := LocationInfo file_1 33 2 33 7
  def loc_49 : location_info := LocationInfo file_1 33 2 33 7
  def loc_50 : location_info := LocationInfo file_1 33 16 33 28
  def loc_51 : location_info := LocationInfo file_1 33 17 33 28
  def loc_52 : location_info := LocationInfo file_1 33 17 33 22
  def loc_53 : location_info := LocationInfo file_1 33 17 33 22
  def loc_54 : location_info := LocationInfo file_1 32 2 32 13
  def loc_55 : location_info := LocationInfo file_1 32 2 32 7
  def loc_56 : location_info := LocationInfo file_1 32 2 32 7
  def loc_57 : location_info := LocationInfo file_1 32 16 32 30
  def loc_58 : location_info := LocationInfo file_1 31 18 31 47
  def loc_59 : location_info := LocationInfo file_1 31 18 31 25
  def loc_60 : location_info := LocationInfo file_1 31 18 31 25
  def loc_61 : location_info := LocationInfo file_1 31 26 31 46
  def loc_66 : location_info := LocationInfo file_1 42 2 42 38
  def loc_67 : location_info := LocationInfo file_1 42 9 42 37
  def loc_68 : location_info := LocationInfo file_1 42 9 42 19
  def loc_69 : location_info := LocationInfo file_1 42 9 42 19
  def loc_70 : location_info := LocationInfo file_1 42 9 42 13
  def loc_71 : location_info := LocationInfo file_1 42 9 42 13
  def loc_72 : location_info := LocationInfo file_1 42 11 42 12
  def loc_73 : location_info := LocationInfo file_1 42 11 42 12
  def loc_74 : location_info := LocationInfo file_1 42 23 42 37
  def loc_77 : location_info := LocationInfo file_1 49 2 49 57
  def loc_78 : location_info := LocationInfo file_1 50 2 50 17
  def loc_79 : location_info := LocationInfo file_1 51 2 51 30
  def loc_80 : location_info := LocationInfo file_1 52 2 52 21
  def loc_81 : location_info := LocationInfo file_1 53 2 53 27
  def loc_82 : location_info := LocationInfo file_1 53 2 53 12
  def loc_83 : location_info := LocationInfo file_1 53 2 53 6
  def loc_84 : location_info := LocationInfo file_1 53 2 53 6
  def loc_85 : location_info := LocationInfo file_1 53 4 53 5
  def loc_86 : location_info := LocationInfo file_1 53 4 53 5
  def loc_87 : location_info := LocationInfo file_1 53 15 53 26
  def loc_88 : location_info := LocationInfo file_1 53 16 53 26
  def loc_89 : location_info := LocationInfo file_1 53 16 53 20
  def loc_90 : location_info := LocationInfo file_1 53 16 53 20
  def loc_91 : location_info := LocationInfo file_1 52 2 52 13
  def loc_92 : location_info := LocationInfo file_1 52 3 52 13
  def loc_93 : location_info := LocationInfo file_1 52 3 52 13
  def loc_94 : location_info := LocationInfo file_1 52 3 52 7
  def loc_95 : location_info := LocationInfo file_1 52 3 52 7
  def loc_96 : location_info := LocationInfo file_1 52 5 52 6
  def loc_97 : location_info := LocationInfo file_1 52 5 52 6
  def loc_98 : location_info := LocationInfo file_1 52 16 52 20
  def loc_99 : location_info := LocationInfo file_1 52 16 52 20
  def loc_100 : location_info := LocationInfo file_1 51 2 51 12
  def loc_101 : location_info := LocationInfo file_1 51 2 51 6
  def loc_102 : location_info := LocationInfo file_1 51 2 51 6
  def loc_103 : location_info := LocationInfo file_1 51 15 51 29
  def loc_104 : location_info := LocationInfo file_1 50 2 50 12
  def loc_105 : location_info := LocationInfo file_1 50 2 50 6
  def loc_106 : location_info := LocationInfo file_1 50 2 50 6
  def loc_107 : location_info := LocationInfo file_1 50 15 50 16
  def loc_108 : location_info := LocationInfo file_1 50 15 50 16
  def loc_109 : location_info := LocationInfo file_1 49 22 49 56
  def loc_110 : location_info := LocationInfo file_1 49 22 49 29
  def loc_111 : location_info := LocationInfo file_1 49 22 49 29
  def loc_112 : location_info := LocationInfo file_1 49 30 49 55
  def loc_117 : location_info := LocationInfo file_1 61 2 63 3
  def loc_118 : location_info := LocationInfo file_1 64 2 64 33
  def loc_119 : location_info := LocationInfo file_1 65 2 65 25
  def loc_120 : location_info := LocationInfo file_1 66 2 71 3
  def loc_121 : location_info := LocationInfo file_1 72 2 72 13
  def loc_122 : location_info := LocationInfo file_1 73 2 73 13
  def loc_123 : location_info := LocationInfo file_1 73 9 73 12
  def loc_124 : location_info := LocationInfo file_1 73 9 73 12
  def loc_125 : location_info := LocationInfo file_1 72 2 72 6
  def loc_126 : location_info := LocationInfo file_1 72 2 72 6
  def loc_127 : location_info := LocationInfo file_1 72 7 72 11
  def loc_128 : location_info := LocationInfo file_1 72 7 72 11
  def loc_129 : location_info := LocationInfo file_1 66 35 69 3
  def loc_130 : location_info := LocationInfo file_1 67 4 67 32
  def loc_131 : location_info := LocationInfo file_1 68 4 68 29
  def loc_132 : location_info := LocationInfo file_1 68 4 68 14
  def loc_133 : location_info := LocationInfo file_1 68 4 68 8
  def loc_134 : location_info := LocationInfo file_1 68 4 68 8
  def loc_135 : location_info := LocationInfo file_1 68 6 68 7
  def loc_136 : location_info := LocationInfo file_1 68 6 68 7
  def loc_137 : location_info := LocationInfo file_1 68 17 68 28
  def loc_138 : location_info := LocationInfo file_1 68 18 68 28
  def loc_139 : location_info := LocationInfo file_1 68 18 68 22
  def loc_140 : location_info := LocationInfo file_1 68 18 68 22
  def loc_141 : location_info := LocationInfo file_1 68 20 68 21
  def loc_142 : location_info := LocationInfo file_1 68 20 68 21
  def loc_143 : location_info := LocationInfo file_1 67 4 67 14
  def loc_144 : location_info := LocationInfo file_1 67 4 67 8
  def loc_145 : location_info := LocationInfo file_1 67 4 67 8
  def loc_146 : location_info := LocationInfo file_1 67 6 67 7
  def loc_147 : location_info := LocationInfo file_1 67 6 67 7
  def loc_148 : location_info := LocationInfo file_1 67 17 67 31
  def loc_149 : location_info := LocationInfo file_1 69 9 71 3
  def loc_150 : location_info := LocationInfo file_1 70 4 70 28
  def loc_151 : location_info := LocationInfo file_1 70 4 70 14
  def loc_152 : location_info := LocationInfo file_1 70 4 70 8
  def loc_153 : location_info := LocationInfo file_1 70 4 70 8
  def loc_154 : location_info := LocationInfo file_1 70 6 70 7
  def loc_155 : location_info := LocationInfo file_1 70 6 70 7
  def loc_156 : location_info := LocationInfo file_1 70 17 70 27
  def loc_157 : location_info := LocationInfo file_1 70 17 70 27
  def loc_158 : location_info := LocationInfo file_1 70 17 70 21
  def loc_159 : location_info := LocationInfo file_1 70 17 70 21
  def loc_160 : location_info := LocationInfo file_1 66 5 66 33
  def loc_161 : location_info := LocationInfo file_1 66 5 66 15
  def loc_162 : location_info := LocationInfo file_1 66 5 66 15
  def loc_163 : location_info := LocationInfo file_1 66 5 66 9
  def loc_164 : location_info := LocationInfo file_1 66 5 66 9
  def loc_165 : location_info := LocationInfo file_1 66 19 66 33
  def loc_166 : location_info := LocationInfo file_1 65 14 65 24
  def loc_167 : location_info := LocationInfo file_1 65 14 65 24
  def loc_168 : location_info := LocationInfo file_1 65 14 65 18
  def loc_169 : location_info := LocationInfo file_1 65 14 65 18
  def loc_172 : location_info := LocationInfo file_1 64 22 64 32
  def loc_173 : location_info := LocationInfo file_1 64 22 64 32
  def loc_174 : location_info := LocationInfo file_1 64 22 64 26
  def loc_175 : location_info := LocationInfo file_1 64 22 64 26
  def loc_176 : location_info := LocationInfo file_1 64 24 64 25
  def loc_177 : location_info := LocationInfo file_1 64 24 64 25
  def loc_180 : location_info := LocationInfo file_1 61 36 63 3
  def loc_181 : location_info := LocationInfo file_1 62 4 62 26
  def loc_182 : location_info := LocationInfo file_1 62 11 62 25
  def loc_183 : location_info := LocationInfo file_1 61 2 63 3
  def loc_184 : location_info := LocationInfo file_1 61 6 61 34
  def loc_185 : location_info := LocationInfo file_1 61 6 61 16
  def loc_186 : location_info := LocationInfo file_1 61 6 61 16
  def loc_187 : location_info := LocationInfo file_1 61 6 61 10
  def loc_188 : location_info := LocationInfo file_1 61 6 61 10
  def loc_189 : location_info := LocationInfo file_1 61 8 61 9
  def loc_190 : location_info := LocationInfo file_1 61 8 61 9
  def loc_191 : location_info := LocationInfo file_1 61 20 61 34

  /- Definition of struct [__cerbty_unnamed_tag_37]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_37 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [queue_elem]. -/
  def struct_queue_elem : struct_layout := {
    sl_members := [
      (some "elem", void*),
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [queue]. -/
  def struct_queue : struct_layout := {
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

  /- Definition of function [init_queue]. -/
  def impl_init_queue (global_xmalloc : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("queue", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "queue" <-{ PtrOp }
          LocInfoE loc_58 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_58 (Call (LocInfoE loc_60 (global_xmalloc)) [ LocInfoE loc_61 (i2v (layout_of struct_queue).ly_size size_t) ]))) ;
        locinfo: loc_42 ;
        LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_56 ("queue")))) at{struct_queue} "head") <-{ PtrOp }
          LocInfoE loc_57 (NULL) ;
        locinfo: loc_43 ;
        LocInfoE loc_47 ((LocInfoE loc_48 (!{PtrOp} (LocInfoE loc_49 ("queue")))) at{struct_queue} "tail") <-{ PtrOp }
          LocInfoE loc_50 (&(LocInfoE loc_51 ((LocInfoE loc_52 (!{PtrOp} (LocInfoE loc_53 ("queue")))) at{struct_queue} "head"))) ;
        locinfo: loc_44 ;
        Return (LocInfoE loc_45 (use{PtrOp} (LocInfoE loc_46 ("queue"))))
      ]> ∅
    )
  }

  /- Definition of function [is_empty]. -/
  def impl_is_empty : function := {
    f_args := [
      ("q", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_66 ;
        Return (LocInfoE loc_67 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_67 ((LocInfoE loc_68 (use{PtrOp} (LocInfoE loc_69 ((LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_72 (!{PtrOp} (LocInfoE loc_73 ("q")))))) at{struct_queue} "head")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_74 (NULL))))))
      ]> ∅
    )
  }

  /- Definition of function [enqueue]. -/
  def impl_enqueue (global_xmalloc : loc): function := {
    f_args := [
      ("q", void*),
      ("v", void*)
    ],
    f_local_vars := [
      ("elem", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "elem" <-{ PtrOp }
          LocInfoE loc_109 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_109 (Call (LocInfoE loc_111 (global_xmalloc)) [ LocInfoE loc_112 (i2v (layout_of struct_queue_elem).ly_size size_t) ]))) ;
        locinfo: loc_78 ;
        LocInfoE loc_104 ((LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("elem")))) at{struct_queue_elem} "elem") <-{ PtrOp }
          LocInfoE loc_107 (use{PtrOp} (LocInfoE loc_108 ("v"))) ;
        locinfo: loc_79 ;
        LocInfoE loc_100 ((LocInfoE loc_101 (!{PtrOp} (LocInfoE loc_102 ("elem")))) at{struct_queue_elem} "next") <-{ PtrOp }
          LocInfoE loc_103 (NULL) ;
        locinfo: loc_80 ;
        LocInfoE loc_92 (!{PtrOp} (LocInfoE loc_93 ((LocInfoE loc_94 (!{PtrOp} (LocInfoE loc_96 (!{PtrOp} (LocInfoE loc_97 ("q")))))) at{struct_queue} "tail"))) <-{ PtrOp }
          LocInfoE loc_98 (use{PtrOp} (LocInfoE loc_99 ("elem"))) ;
        locinfo: loc_81 ;
        LocInfoE loc_82 ((LocInfoE loc_83 (!{PtrOp} (LocInfoE loc_85 (!{PtrOp} (LocInfoE loc_86 ("q")))))) at{struct_queue} "tail") <-{ PtrOp }
          LocInfoE loc_87 (&(LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("elem")))) at{struct_queue_elem} "next"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [dequeue]. -/
  def impl_dequeue (global_free : loc): function := {
    f_args := [
      ("q", void*)
    ],
    f_local_vars := [
      ("elem", void*),
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_184 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_184 ((LocInfoE loc_185 (use{PtrOp} (LocInfoE loc_186 ((LocInfoE loc_187 (!{PtrOp} (LocInfoE loc_189 (!{PtrOp} (LocInfoE loc_190 ("q")))))) at{struct_queue} "head")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_191 (NULL)))
        then
        locinfo: loc_181 ;
          Goto "#5"
        else
        Goto "#6"
      ]> (
      <[ "#1" :=
        "elem" <-{ PtrOp }
          LocInfoE loc_172 (use{PtrOp} (LocInfoE loc_173 ((LocInfoE loc_174 (!{PtrOp} (LocInfoE loc_176 (!{PtrOp} (LocInfoE loc_177 ("q")))))) at{struct_queue} "head"))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_166 (use{PtrOp} (LocInfoE loc_167 ((LocInfoE loc_168 (!{PtrOp} (LocInfoE loc_169 ("elem")))) at{struct_queue_elem} "elem"))) ;
        locinfo: loc_160 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_160 ((LocInfoE loc_161 (use{PtrOp} (LocInfoE loc_162 ((LocInfoE loc_163 (!{PtrOp} (LocInfoE loc_164 ("elem")))) at{struct_queue_elem} "next")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_165 (NULL)))
        then
        locinfo: loc_130 ;
          Goto "#3"
        else
        locinfo: loc_150 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_121 ;
        expr: (LocInfoE loc_121 (Call (LocInfoE loc_126 (global_free)) [ LocInfoE loc_127 (use{PtrOp} (LocInfoE loc_128 ("elem"))) ])) ;
        locinfo: loc_122 ;
        Return (LocInfoE loc_123 (use{PtrOp} (LocInfoE loc_124 ("ret"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_130 ;
        LocInfoE loc_143 ((LocInfoE loc_144 (!{PtrOp} (LocInfoE loc_146 (!{PtrOp} (LocInfoE loc_147 ("q")))))) at{struct_queue} "head") <-{ PtrOp }
          LocInfoE loc_148 (NULL) ;
        locinfo: loc_131 ;
        LocInfoE loc_132 ((LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_135 (!{PtrOp} (LocInfoE loc_136 ("q")))))) at{struct_queue} "tail") <-{ PtrOp }
          LocInfoE loc_137 (&(LocInfoE loc_138 ((LocInfoE loc_139 (!{PtrOp} (LocInfoE loc_141 (!{PtrOp} (LocInfoE loc_142 ("q")))))) at{struct_queue} "head"))) ;
        locinfo: loc_121 ;
        Goto "#2"
      ]> (
      <[ "#4" :=
        locinfo: loc_150 ;
        LocInfoE loc_151 ((LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_154 (!{PtrOp} (LocInfoE loc_155 ("q")))))) at{struct_queue} "head") <-{ PtrOp }
          LocInfoE loc_156 (use{PtrOp} (LocInfoE loc_157 ((LocInfoE loc_158 (!{PtrOp} (LocInfoE loc_159 ("elem")))) at{struct_queue_elem} "next"))) ;
        locinfo: loc_121 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_181 ;
        Return (LocInfoE loc_182 (NULL))
      ]> (
      <[ "#6" :=
        Goto "#1"
      ]> ∅))))))
    )
  }
end code
end RefinedCExamples.examples.queue.generated_code
