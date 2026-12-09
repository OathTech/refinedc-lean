/* Bounds alone leave the liveness premise of pointer comparison unproved. */
[[rc::parameters("base : loc", "i : Int", "j : Int", "n : Nat")]]
[[rc::args("&own<array_ptr<u8,base,i,n>>", "&own<array_ptr<u8,base,j,n>>")]]
[[rc::requires("{0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n}")]]
[[rc::returns("{decide (i ≠ j)} @ boolean<i32>")]]
int without_owner(const unsigned char *p, const unsigned char *q) {
    return p != q;
}
