/* Compare two views of the libxml2 buffer, preserving its initialized and unknown bytes. */
//@rc::import buffer_storage from RefinedCExamples.libxml2.surface.buffer_core
//@rc::import buffer_ops_rules from RefinedCExamples.libxml2.surface.buffer_core (for proofs only)
[[rc::parameters("base : loc", "i : Int", "j : Int", "raw : {List (Option Int)}", "mode : OwnState")]]
[[rc::args("&own<array_ptr<u8,base,i,{raw.length}>>", "&own<array_ptr<u8,base,j,{raw.length}>>")]]
[[rc::requires("{0 ≤ i ∧ i < raw.length ∧ 0 ≤ j ∧ j < raw.length}")]]
[[rc::requires("[base ◁ₗ{mode} array u8 (byteCells raw)]")]]
[[rc::ensures("[base ◁ₗ{mode} array u8 (byteCells raw)]")]]
[[rc::returns("{decide (i ≠ j)} @ boolean<i32>")]]
[[rc::tactics("all_goals (simp only [byteCells, List.length_map]; omega)")]]
int buffer_offsets_differ(const unsigned char *p, const unsigned char *q) {
    return p != q;
}
