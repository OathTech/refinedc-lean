import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code
/- Generated from [examples/VerifyThis2021/challenge1.c]. -/
section code
  def file_0 : String := "examples/VerifyThis2021/challenge1.c"
  def loc_2 : location_info := LocationInfo file_0 50 2 50 19
  def loc_3 : location_info := LocationInfo file_0 62 2 64 3
  def loc_4 : location_info := LocationInfo file_0 66 2 68 3
  def loc_5 : location_info := LocationInfo file_0 70 2 70 19
  def loc_6 : location_info := LocationInfo file_0 79 2 81 3
  def loc_7 : location_info := LocationInfo file_0 83 2 83 22
  def loc_8 : location_info := LocationInfo file_0 84 2 84 18
  def loc_9 : location_info := LocationInfo file_0 85 2 85 14
  def loc_10 : location_info := LocationInfo file_0 88 2 88 15
  def loc_11 : location_info := LocationInfo file_0 97 2 103 3
  def loc_12 : location_info := LocationInfo file_0 105 2 105 11
  def loc_13 : location_info := LocationInfo file_0 105 9 105 10
  def loc_14 : location_info := LocationInfo file_0 97 15 103 3
  def loc_15 : location_info := LocationInfo file_0 98 4 98 16
  def loc_16 : location_info := LocationInfo file_0 99 4 99 16
  def loc_17 : location_info := LocationInfo file_0 100 4 100 16
  def loc_18 : location_info := LocationInfo file_0 101 4 101 14
  def loc_19 : location_info := LocationInfo file_0 102 4 102 14
  def loc_20 : location_info := LocationInfo file_0 102 4 102 5
  def loc_21 : location_info := LocationInfo file_0 102 8 102 13
  def loc_22 : location_info := LocationInfo file_0 102 8 102 9
  def loc_23 : location_info := LocationInfo file_0 102 8 102 9
  def loc_24 : location_info := LocationInfo file_0 102 12 102 13
  def loc_25 : location_info := LocationInfo file_0 101 4 101 5
  def loc_26 : location_info := LocationInfo file_0 101 8 101 13
  def loc_27 : location_info := LocationInfo file_0 101 8 101 9
  def loc_28 : location_info := LocationInfo file_0 101 8 101 9
  def loc_29 : location_info := LocationInfo file_0 101 12 101 13
  def loc_30 : location_info := LocationInfo file_0 100 4 100 8
  def loc_31 : location_info := LocationInfo file_0 100 4 100 8
  def loc_32 : location_info := LocationInfo file_0 100 4 100 5
  def loc_33 : location_info := LocationInfo file_0 100 4 100 5
  def loc_34 : location_info := LocationInfo file_0 100 6 100 7
  def loc_35 : location_info := LocationInfo file_0 100 6 100 7
  def loc_36 : location_info := LocationInfo file_0 100 11 100 15
  def loc_37 : location_info := LocationInfo file_0 100 11 100 15
  def loc_38 : location_info := LocationInfo file_0 99 4 99 8
  def loc_39 : location_info := LocationInfo file_0 99 4 99 8
  def loc_40 : location_info := LocationInfo file_0 99 4 99 5
  def loc_41 : location_info := LocationInfo file_0 99 4 99 5
  def loc_42 : location_info := LocationInfo file_0 99 6 99 7
  def loc_43 : location_info := LocationInfo file_0 99 6 99 7
  def loc_44 : location_info := LocationInfo file_0 99 11 99 15
  def loc_45 : location_info := LocationInfo file_0 99 11 99 15
  def loc_46 : location_info := LocationInfo file_0 99 11 99 15
  def loc_47 : location_info := LocationInfo file_0 99 11 99 12
  def loc_48 : location_info := LocationInfo file_0 99 11 99 12
  def loc_49 : location_info := LocationInfo file_0 99 13 99 14
  def loc_50 : location_info := LocationInfo file_0 99 13 99 14
  def loc_51 : location_info := LocationInfo file_0 98 4 98 8
  def loc_52 : location_info := LocationInfo file_0 98 11 98 15
  def loc_53 : location_info := LocationInfo file_0 98 11 98 15
  def loc_54 : location_info := LocationInfo file_0 98 11 98 15
  def loc_55 : location_info := LocationInfo file_0 98 11 98 12
  def loc_56 : location_info := LocationInfo file_0 98 11 98 12
  def loc_57 : location_info := LocationInfo file_0 98 13 98 14
  def loc_58 : location_info := LocationInfo file_0 98 13 98 14
  def loc_59 : location_info := LocationInfo file_0 97 8 97 13
  def loc_60 : location_info := LocationInfo file_0 97 8 97 9
  def loc_61 : location_info := LocationInfo file_0 97 8 97 9
  def loc_62 : location_info := LocationInfo file_0 97 12 97 13
  def loc_63 : location_info := LocationInfo file_0 97 12 97 13
  def loc_64 : location_info := LocationInfo file_0 88 2 88 3
  def loc_65 : location_info := LocationInfo file_0 88 6 88 14
  def loc_66 : location_info := LocationInfo file_0 88 6 88 10
  def loc_67 : location_info := LocationInfo file_0 88 6 88 10
  def loc_68 : location_info := LocationInfo file_0 88 13 88 14
  def loc_69 : location_info := LocationInfo file_0 85 2 85 6
  def loc_70 : location_info := LocationInfo file_0 85 2 85 6
  def loc_71 : location_info := LocationInfo file_0 85 2 85 3
  def loc_72 : location_info := LocationInfo file_0 85 2 85 3
  def loc_73 : location_info := LocationInfo file_0 85 4 85 5
  def loc_74 : location_info := LocationInfo file_0 85 4 85 5
  def loc_75 : location_info := LocationInfo file_0 85 9 85 13
  def loc_76 : location_info := LocationInfo file_0 85 9 85 13
  def loc_77 : location_info := LocationInfo file_0 84 2 84 10
  def loc_78 : location_info := LocationInfo file_0 84 2 84 10
  def loc_79 : location_info := LocationInfo file_0 84 2 84 3
  def loc_80 : location_info := LocationInfo file_0 84 2 84 3
  def loc_81 : location_info := LocationInfo file_0 84 4 84 9
  def loc_82 : location_info := LocationInfo file_0 84 4 84 5
  def loc_83 : location_info := LocationInfo file_0 84 4 84 5
  def loc_84 : location_info := LocationInfo file_0 84 8 84 9
  def loc_85 : location_info := LocationInfo file_0 84 13 84 17
  def loc_86 : location_info := LocationInfo file_0 84 13 84 17
  def loc_87 : location_info := LocationInfo file_0 84 13 84 17
  def loc_88 : location_info := LocationInfo file_0 84 13 84 14
  def loc_89 : location_info := LocationInfo file_0 84 13 84 14
  def loc_90 : location_info := LocationInfo file_0 84 15 84 16
  def loc_91 : location_info := LocationInfo file_0 84 15 84 16
  def loc_92 : location_info := LocationInfo file_0 83 13 83 21
  def loc_93 : location_info := LocationInfo file_0 83 13 83 21
  def loc_94 : location_info := LocationInfo file_0 83 13 83 21
  def loc_95 : location_info := LocationInfo file_0 83 13 83 14
  def loc_96 : location_info := LocationInfo file_0 83 13 83 14
  def loc_97 : location_info := LocationInfo file_0 83 15 83 20
  def loc_98 : location_info := LocationInfo file_0 83 15 83 16
  def loc_99 : location_info := LocationInfo file_0 83 15 83 16
  def loc_100 : location_info := LocationInfo file_0 83 19 83 20
  def loc_103 : location_info := LocationInfo file_0 79 24 81 3
  def loc_104 : location_info := LocationInfo file_0 80 4 80 14
  def loc_105 : location_info := LocationInfo file_0 80 4 80 5
  def loc_106 : location_info := LocationInfo file_0 80 8 80 13
  def loc_107 : location_info := LocationInfo file_0 80 8 80 9
  def loc_108 : location_info := LocationInfo file_0 80 8 80 9
  def loc_109 : location_info := LocationInfo file_0 80 12 80 13
  def loc_110 : location_info := LocationInfo file_0 79 8 79 22
  def loc_111 : location_info := LocationInfo file_0 79 8 79 12
  def loc_112 : location_info := LocationInfo file_0 79 8 79 12
  def loc_113 : location_info := LocationInfo file_0 79 8 79 12
  def loc_114 : location_info := LocationInfo file_0 79 8 79 9
  def loc_115 : location_info := LocationInfo file_0 79 8 79 9
  def loc_116 : location_info := LocationInfo file_0 79 10 79 11
  def loc_117 : location_info := LocationInfo file_0 79 10 79 11
  def loc_118 : location_info := LocationInfo file_0 79 16 79 22
  def loc_119 : location_info := LocationInfo file_0 79 16 79 22
  def loc_120 : location_info := LocationInfo file_0 79 16 79 22
  def loc_121 : location_info := LocationInfo file_0 79 16 79 17
  def loc_122 : location_info := LocationInfo file_0 79 16 79 17
  def loc_123 : location_info := LocationInfo file_0 79 18 79 21
  def loc_124 : location_info := LocationInfo file_0 79 18 79 19
  def loc_125 : location_info := LocationInfo file_0 79 18 79 19
  def loc_126 : location_info := LocationInfo file_0 79 20 79 21
  def loc_127 : location_info := LocationInfo file_0 70 10 70 18
  def loc_128 : location_info := LocationInfo file_0 70 10 70 14
  def loc_129 : location_info := LocationInfo file_0 70 10 70 14
  def loc_130 : location_info := LocationInfo file_0 70 17 70 18
  def loc_133 : location_info := LocationInfo file_0 66 14 68 3
  def loc_134 : location_info := LocationInfo file_0 67 4 67 13
  def loc_135 : location_info := LocationInfo file_0 67 11 67 12
  def loc_136 : location_info := LocationInfo file_0 66 2 68 3
  def loc_137 : location_info := LocationInfo file_0 66 6 66 12
  def loc_138 : location_info := LocationInfo file_0 66 6 66 7
  def loc_139 : location_info := LocationInfo file_0 66 6 66 7
  def loc_140 : location_info := LocationInfo file_0 66 11 66 12
  def loc_141 : location_info := LocationInfo file_0 62 35 64 3
  def loc_142 : location_info := LocationInfo file_0 63 4 63 14
  def loc_143 : location_info := LocationInfo file_0 63 4 63 5
  def loc_144 : location_info := LocationInfo file_0 63 8 63 13
  def loc_145 : location_info := LocationInfo file_0 63 8 63 9
  def loc_146 : location_info := LocationInfo file_0 63 8 63 9
  def loc_147 : location_info := LocationInfo file_0 63 12 63 13
  def loc_148 : location_info := LocationInfo file_0 62 8 62 33
  def loc_149 : location_info := LocationInfo file_0 62 8 62 13
  def loc_150 : location_info := LocationInfo file_0 62 8 62 9
  def loc_151 : location_info := LocationInfo file_0 62 8 62 9
  def loc_152 : location_info := LocationInfo file_0 62 12 62 13
  def loc_153 : location_info := LocationInfo file_0 62 17 62 33
  def loc_154 : location_info := LocationInfo file_0 62 17 62 25
  def loc_155 : location_info := LocationInfo file_0 62 17 62 25
  def loc_156 : location_info := LocationInfo file_0 62 17 62 25
  def loc_157 : location_info := LocationInfo file_0 62 17 62 18
  def loc_158 : location_info := LocationInfo file_0 62 17 62 18
  def loc_159 : location_info := LocationInfo file_0 62 19 62 24
  def loc_160 : location_info := LocationInfo file_0 62 19 62 20
  def loc_161 : location_info := LocationInfo file_0 62 19 62 20
  def loc_162 : location_info := LocationInfo file_0 62 23 62 24
  def loc_163 : location_info := LocationInfo file_0 62 29 62 33
  def loc_164 : location_info := LocationInfo file_0 62 29 62 33
  def loc_165 : location_info := LocationInfo file_0 62 29 62 33
  def loc_166 : location_info := LocationInfo file_0 62 29 62 30
  def loc_167 : location_info := LocationInfo file_0 62 29 62 30
  def loc_168 : location_info := LocationInfo file_0 62 31 62 32
  def loc_169 : location_info := LocationInfo file_0 62 31 62 32
  def loc_170 : location_info := LocationInfo file_0 50 10 50 18
  def loc_171 : location_info := LocationInfo file_0 50 10 50 14
  def loc_172 : location_info := LocationInfo file_0 50 10 50 14
  def loc_173 : location_info := LocationInfo file_0 50 17 50 18
  def loc_178 : location_info := LocationInfo file_0 162 2 162 24
  def loc_179 : location_info := LocationInfo file_0 163 2 163 12
  def loc_180 : location_info := LocationInfo file_0 166 2 168 3
  def loc_181 : location_info := LocationInfo file_0 170 2 170 16
  def loc_182 : location_info := LocationInfo file_0 171 2 171 29
  def loc_183 : location_info := LocationInfo file_0 172 2 172 22
  def loc_184 : location_info := LocationInfo file_0 180 2 183 3
  def loc_185 : location_info := LocationInfo file_0 186 2 186 11
  def loc_186 : location_info := LocationInfo file_0 186 9 186 10
  def loc_187 : location_info := LocationInfo file_0 186 9 186 10
  def loc_188 : location_info := LocationInfo file_0 180 23 183 3
  def loc_189 : location_info := LocationInfo file_0 181 4 181 31
  def loc_190 : location_info := LocationInfo file_0 182 4 182 24
  def loc_191 : location_info := LocationInfo file_0 182 4 182 13
  def loc_192 : location_info := LocationInfo file_0 182 4 182 13
  def loc_193 : location_info := LocationInfo file_0 182 14 182 16
  def loc_194 : location_info := LocationInfo file_0 182 15 182 16
  def loc_195 : location_info := LocationInfo file_0 182 18 182 22
  def loc_196 : location_info := LocationInfo file_0 182 18 182 22
  def loc_197 : location_info := LocationInfo file_0 181 4 181 8
  def loc_198 : location_info := LocationInfo file_0 181 11 181 30
  def loc_199 : location_info := LocationInfo file_0 181 11 181 21
  def loc_200 : location_info := LocationInfo file_0 181 11 181 21
  def loc_201 : location_info := LocationInfo file_0 181 22 181 23
  def loc_202 : location_info := LocationInfo file_0 181 22 181 23
  def loc_203 : location_info := LocationInfo file_0 181 25 181 29
  def loc_204 : location_info := LocationInfo file_0 181 25 181 29
  def loc_205 : location_info := LocationInfo file_0 180 8 180 21
  def loc_206 : location_info := LocationInfo file_0 180 8 180 12
  def loc_207 : location_info := LocationInfo file_0 180 8 180 12
  def loc_208 : location_info := LocationInfo file_0 180 13 180 14
  def loc_209 : location_info := LocationInfo file_0 180 13 180 14
  def loc_210 : location_info := LocationInfo file_0 180 16 180 20
  def loc_211 : location_info := LocationInfo file_0 180 16 180 20
  def loc_212 : location_info := LocationInfo file_0 172 2 172 11
  def loc_213 : location_info := LocationInfo file_0 172 2 172 11
  def loc_214 : location_info := LocationInfo file_0 172 12 172 14
  def loc_215 : location_info := LocationInfo file_0 172 13 172 14
  def loc_216 : location_info := LocationInfo file_0 172 16 172 20
  def loc_217 : location_info := LocationInfo file_0 172 16 172 20
  def loc_218 : location_info := LocationInfo file_0 171 2 171 6
  def loc_219 : location_info := LocationInfo file_0 171 9 171 28
  def loc_220 : location_info := LocationInfo file_0 171 9 171 19
  def loc_221 : location_info := LocationInfo file_0 171 9 171 19
  def loc_222 : location_info := LocationInfo file_0 171 20 171 21
  def loc_223 : location_info := LocationInfo file_0 171 20 171 21
  def loc_224 : location_info := LocationInfo file_0 171 23 171 27
  def loc_225 : location_info := LocationInfo file_0 171 23 171 27
  def loc_226 : location_info := LocationInfo file_0 170 2 170 6
  def loc_227 : location_info := LocationInfo file_0 170 2 170 6
  def loc_228 : location_info := LocationInfo file_0 170 7 170 8
  def loc_229 : location_info := LocationInfo file_0 170 7 170 8
  def loc_230 : location_info := LocationInfo file_0 170 10 170 14
  def loc_231 : location_info := LocationInfo file_0 170 10 170 14
  def loc_232 : location_info := LocationInfo file_0 166 17 168 3
  def loc_233 : location_info := LocationInfo file_0 167 4 167 13
  def loc_234 : location_info := LocationInfo file_0 167 11 167 12
  def loc_235 : location_info := LocationInfo file_0 167 11 167 12
  def loc_236 : location_info := LocationInfo file_0 166 2 168 3
  def loc_237 : location_info := LocationInfo file_0 166 6 166 15
  def loc_238 : location_info := LocationInfo file_0 166 6 166 10
  def loc_239 : location_info := LocationInfo file_0 166 6 166 10
  def loc_240 : location_info := LocationInfo file_0 166 14 166 15
  def loc_241 : location_info := LocationInfo file_0 162 13 162 23
  def loc_242 : location_info := LocationInfo file_0 162 13 162 21
  def loc_243 : location_info := LocationInfo file_0 162 13 162 21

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

  /- Definition of function [next]. -/
  def impl_next : function := {
    f_args := [
      ("A", void*),
      ("size", it_layout i32)
    ],
    f_local_vars := [
      ("i", it_layout i32),
      ("temp", it_layout i32),
      ("j", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp i32 }
          LocInfoE loc_170 ((LocInfoE loc_171 (use{IntOp i32} (LocInfoE loc_172 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_173 (i2v 1 i32))) ;
        locinfo: loc_3 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_148 ;
        if{IntOp i32, none}: LocInfoE loc_148 ((LocInfoE loc_149 ((LocInfoE loc_150 (use{IntOp i32} (LocInfoE loc_151 ("i")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_152 (i2v 0 i32)))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_153 ((LocInfoE loc_154 (use{IntOp i32} (LocInfoE loc_156 ((LocInfoE loc_157 (!{PtrOp} (LocInfoE loc_158 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_159 ((LocInfoE loc_160 (use{IntOp i32} (LocInfoE loc_161 ("i")))) -{IntOp i32, IntOp i32} (LocInfoE loc_162 (i2v 1 i32)))))))) ≥{IntOp i32, IntOp i32, i32} (LocInfoE loc_163 (use{IntOp i32} (LocInfoE loc_165 ((LocInfoE loc_166 (!{PtrOp} (LocInfoE loc_167 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_168 (use{IntOp i32} (LocInfoE loc_169 ("i")))))))))))
        then
        locinfo: loc_142 ;
          Goto "#2"
        else
        locinfo: loc_137 ;
          Goto "#3"
      ]> (
      <[ "#10" :=
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_13 (i2v 1 i32))))
      ]> (
      <[ "#11" :=
        locinfo: loc_134 ;
        Return (LocInfoE loc_135 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_135 (i2v 0 i32))))
      ]> (
      <[ "#12" :=
        Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_142 ;
        LocInfoE loc_143 ("i") <-{ IntOp i32 }
          LocInfoE loc_144 ((LocInfoE loc_145 (use{IntOp i32} (LocInfoE loc_146 ("i")))) -{IntOp i32, IntOp i32} (LocInfoE loc_147 (i2v 1 i32))) ;
        locinfo: loc_3 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_137 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_137 ((LocInfoE loc_138 (use{IntOp i32} (LocInfoE loc_139 ("i")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_140 (i2v 0 i32)))
        then
        locinfo: loc_134 ;
          Goto "#11"
        else
        Goto "#12"
      ]> (
      <[ "#4" :=
        "j" <-{ IntOp i32 }
          LocInfoE loc_127 ((LocInfoE loc_128 (use{IntOp i32} (LocInfoE loc_129 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_130 (i2v 1 i32))) ;
        locinfo: loc_6 ;
        Goto "#5"
      ]> (
      <[ "#5" :=
        locinfo: loc_110 ;
        if{IntOp i32, none}: LocInfoE loc_110 ((LocInfoE loc_111 (use{IntOp i32} (LocInfoE loc_113 ((LocInfoE loc_114 (!{PtrOp} (LocInfoE loc_115 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_116 (use{IntOp i32} (LocInfoE loc_117 ("j")))))))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_118 (use{IntOp i32} (LocInfoE loc_120 ((LocInfoE loc_121 (!{PtrOp} (LocInfoE loc_122 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_123 ((LocInfoE loc_124 (use{IntOp i32} (LocInfoE loc_125 ("i")))) -{IntOp i32, IntOp i32} (LocInfoE loc_126 (i2v 1 i32)))))))))
        then
        locinfo: loc_104 ;
          Goto "#6"
        else
        Goto "#7"
      ]> (
      <[ "#6" :=
        locinfo: loc_104 ;
        LocInfoE loc_105 ("j") <-{ IntOp i32 }
          LocInfoE loc_106 ((LocInfoE loc_107 (use{IntOp i32} (LocInfoE loc_108 ("j")))) -{IntOp i32, IntOp i32} (LocInfoE loc_109 (i2v 1 i32))) ;
        locinfo: loc_6 ;
        Goto "#5"
      ]> (
      <[ "#7" :=
        "temp" <-{ IntOp i32 }
          LocInfoE loc_92 (use{IntOp i32} (LocInfoE loc_94 ((LocInfoE loc_95 (!{PtrOp} (LocInfoE loc_96 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_97 ((LocInfoE loc_98 (use{IntOp i32} (LocInfoE loc_99 ("i")))) -{IntOp i32, IntOp i32} (LocInfoE loc_100 (i2v 1 i32))))))) ;
        locinfo: loc_8 ;
        LocInfoE loc_78 ((LocInfoE loc_79 (!{PtrOp} (LocInfoE loc_80 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp i32} (LocInfoE loc_83 ("i")))) -{IntOp i32, IntOp i32} (LocInfoE loc_84 (i2v 1 i32))))) <-{ IntOp i32 }
          LocInfoE loc_85 (use{IntOp i32} (LocInfoE loc_87 ((LocInfoE loc_88 (!{PtrOp} (LocInfoE loc_89 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_90 (use{IntOp i32} (LocInfoE loc_91 ("j"))))))) ;
        locinfo: loc_9 ;
        LocInfoE loc_70 ((LocInfoE loc_71 (!{PtrOp} (LocInfoE loc_72 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_73 (use{IntOp i32} (LocInfoE loc_74 ("j"))))) <-{ IntOp i32 }
          LocInfoE loc_75 (use{IntOp i32} (LocInfoE loc_76 ("temp"))) ;
        locinfo: loc_10 ;
        LocInfoE loc_64 ("j") <-{ IntOp i32 }
          LocInfoE loc_65 ((LocInfoE loc_66 (use{IntOp i32} (LocInfoE loc_67 ("size")))) -{IntOp i32, IntOp i32} (LocInfoE loc_68 (i2v 1 i32))) ;
        locinfo: loc_11 ;
        Goto "#8"
      ]> (
      <[ "#8" :=
        locinfo: loc_59 ;
        if{IntOp i32, none}: LocInfoE loc_59 ((LocInfoE loc_60 (use{IntOp i32} (LocInfoE loc_61 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_62 (use{IntOp i32} (LocInfoE loc_63 ("j")))))
        then
        locinfo: loc_15 ;
          Goto "#9"
        else
        locinfo: loc_12 ;
          Goto "#10"
      ]> (
      <[ "#9" :=
        locinfo: loc_15 ;
        LocInfoE loc_51 ("temp") <-{ IntOp i32 }
          LocInfoE loc_52 (use{IntOp i32} (LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_56 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_57 (use{IntOp i32} (LocInfoE loc_58 ("i"))))))) ;
        locinfo: loc_16 ;
        LocInfoE loc_39 ((LocInfoE loc_40 (!{PtrOp} (LocInfoE loc_41 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_42 (use{IntOp i32} (LocInfoE loc_43 ("i"))))) <-{ IntOp i32 }
          LocInfoE loc_44 (use{IntOp i32} (LocInfoE loc_46 ((LocInfoE loc_47 (!{PtrOp} (LocInfoE loc_48 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_49 (use{IntOp i32} (LocInfoE loc_50 ("j"))))))) ;
        locinfo: loc_17 ;
        LocInfoE loc_31 ((LocInfoE loc_32 (!{PtrOp} (LocInfoE loc_33 ("A")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_34 (use{IntOp i32} (LocInfoE loc_35 ("j"))))) <-{ IntOp i32 }
          LocInfoE loc_36 (use{IntOp i32} (LocInfoE loc_37 ("temp"))) ;
        locinfo: loc_18 ;
        LocInfoE loc_25 ("i") <-{ IntOp i32 }
          LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp i32} (LocInfoE loc_28 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_29 (i2v 1 i32))) ;
        locinfo: loc_19 ;
        LocInfoE loc_20 ("j") <-{ IntOp i32 }
          LocInfoE loc_21 ((LocInfoE loc_22 (use{IntOp i32} (LocInfoE loc_23 ("j")))) -{IntOp i32, IntOp i32} (LocInfoE loc_24 (i2v 1 i32))) ;
        locinfo: loc_11 ;
        Goto "#8"
      ]> ∅))))))))))))
    )
  }

  /- Definition of function [permut]. -/
  def impl_permut (global_copy_array global_list_new global_list_snoc global_next global_sort : loc): function := {
    f_args := [
      ("A", void*),
      ("size", it_layout i32)
    ],
    f_local_vars := [
      ("copy", void*),
      ("l", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "l" <-{ PtrOp }
          LocInfoE loc_241 (Call (LocInfoE loc_243 (global_list_new)) [  ]) ;
        locinfo: loc_237 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_237 ((LocInfoE loc_238 (use{IntOp i32} (LocInfoE loc_239 ("size")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_240 (i2v 0 i32)))
        then
        locinfo: loc_233 ;
          Goto "#5"
        else
        locinfo: loc_181 ;
          Goto "#6"
      ]> (
      <[ "#1" :=
        locinfo: loc_181 ;
        expr: (LocInfoE loc_181 (Call (LocInfoE loc_227 (global_sort)) [ LocInfoE loc_228 (use{PtrOp} (LocInfoE loc_229 ("A"))) ,
        LocInfoE loc_230 (use{IntOp i32} (LocInfoE loc_231 ("size"))) ])) ;
        locinfo: loc_182 ;
        LocInfoE loc_218 ("copy") <-{ PtrOp }
          LocInfoE loc_219 (Call (LocInfoE loc_221 (global_copy_array)) [ LocInfoE loc_222 (use{PtrOp} (LocInfoE loc_223 ("A"))) ,
          LocInfoE loc_224 (use{IntOp i32} (LocInfoE loc_225 ("size"))) ]) ;
        locinfo: loc_183 ;
        expr: (LocInfoE loc_183 (Call (LocInfoE loc_213 (global_list_snoc)) [ LocInfoE loc_214 (&(LocInfoE loc_215 ("l"))) ,
        LocInfoE loc_216 (use{PtrOp} (LocInfoE loc_217 ("copy"))) ])) ;
        locinfo: loc_184 ;
        Goto "#2"
      ]> (
      <[ "#2" :=
        locinfo: loc_205 ;
        if{BoolOp, none}: LocInfoE loc_205 (Call (LocInfoE loc_207 (global_next)) [ LocInfoE loc_208 (use{PtrOp} (LocInfoE loc_209 ("A"))) ,
                          LocInfoE loc_210 (use{IntOp i32} (LocInfoE loc_211 ("size"))) ])
        then
        locinfo: loc_189 ;
          Goto "#3"
        else
        locinfo: loc_185 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_189 ;
        LocInfoE loc_197 ("copy") <-{ PtrOp }
          LocInfoE loc_198 (Call (LocInfoE loc_200 (global_copy_array)) [ LocInfoE loc_201 (use{PtrOp} (LocInfoE loc_202 ("A"))) ,
          LocInfoE loc_203 (use{IntOp i32} (LocInfoE loc_204 ("size"))) ]) ;
        locinfo: loc_190 ;
        expr: (LocInfoE loc_190 (Call (LocInfoE loc_192 (global_list_snoc)) [ LocInfoE loc_193 (&(LocInfoE loc_194 ("l"))) ,
        LocInfoE loc_195 (use{PtrOp} (LocInfoE loc_196 ("copy"))) ])) ;
        locinfo: loc_184 ;
        Goto "#2"
      ]> (
      <[ "#4" :=
        locinfo: loc_185 ;
        Return (LocInfoE loc_186 (use{PtrOp} (LocInfoE loc_187 ("l"))))
      ]> (
      <[ "#5" :=
        locinfo: loc_233 ;
        Return (LocInfoE loc_234 (use{PtrOp} (LocInfoE loc_235 ("l"))))
      ]> (
      <[ "#6" :=
        locinfo: loc_181 ;
        Goto "#1"
      ]> ∅))))))
    )
  }
end code
end RefinedCExamples.examples.VerifyThis2021.challenge1.generated_code
