/* Target ABI control. GCC gives this floating type a 16-byte representation. */
typedef long double wide;
enum { wide_size = sizeof(wide) };

[[rc::returns("{8} @ int<i32>")]]
int folded_layout_size(void) {
    return wide_size;
}
