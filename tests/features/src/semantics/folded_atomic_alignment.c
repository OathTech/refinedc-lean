/* Target ABI control. GCC aligns this four-byte atomic object to four bytes. */
struct W { char bytes[4]; };
enum { atomic_alignment = _Alignof(_Atomic(struct W)) };

[[rc::returns("{1} @ int<i32>")]]
int folded_atomic_alignment(void) {
    return atomic_alignment;
}
