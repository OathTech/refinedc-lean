import RefinedCExamples.libxml2.surface.buffer_core.buffer_storage

/- storage_extra.v:361: upstream's negative typeclass guard,
using the TCUnless counterpart. -/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI
open RefinedCExamples.libxml2.surface.buffer_core.buffer_storage
namespace RefinedCExamples.libxml2.surface.buffer_core.buffer_rules
variable {GF : BundledGFunctors} [TypeG GF]
@[li_instance] instance (priority := 1001 - 1) storage_alias_loc_inst (l : loc) (β : OwnState) (ly : layout)
    (base : loc) (idx : Int) (len : Nat) (M : LiModal GF)
    [TCUnless (TCFastDone (l = base offset{ly}ₗ idx))] :
    SimplifyHyp iprop(l ◁ₗ{β} array_ptr (GF := GF) ly base idx len) M (some 0) :=
  ⟨fun T => i2p (storage_alias_loc l β ly base idx len M T)⟩

end RefinedCExamples.libxml2.surface.buffer_core.buffer_rules
