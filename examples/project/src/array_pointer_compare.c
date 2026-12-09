/* Compare two views while keeping the backing array available to the caller. */
[[rc::parameters("base : loc", "i : Int", "j : Int", "n : Nat")]]
[[rc::args("&own<array_ptr<u8,base,i,n>>", "&own<array_ptr<u8,base,j,n>>")]]
[[rc::requires("{0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n}")]]
[[rc::requires("[base ◁ₗ array u8 (List.replicate n (uninit u8))]")]]
[[rc::ensures("[base ◁ₗ array u8 (List.replicate n (uninit u8))]")]]
[[rc::returns("{decide (i ≠ j)} @ boolean<i32>")]]
int byte_offsets_differ(const unsigned char *p, const unsigned char *q) {
    return p != q;
}

[[rc::parameters("base : loc", "i : Int", "j : Int", "xs : {List Int}")]]
[[rc::args("&own<array_ptr<i32,base,i,{xs.length}>>", "&own<array_ptr<i32,base,j,{xs.length}>>")]]
[[rc::requires("{0 ≤ i ∧ i < xs.length ∧ 0 ≤ j ∧ j < xs.length}")]]
[[rc::requires("[base ◁ₗ array i32 (xs.map (fun z => z @@ int i32))]")]]
[[rc::ensures("[base ◁ₗ array i32 (xs.map (fun z => z @@ int i32))]")]]
[[rc::returns("{decide (i = j)} @ boolean<i32>")]]
int int_offsets_equal(const int *p, const int *q) {
    return p == q;
}
