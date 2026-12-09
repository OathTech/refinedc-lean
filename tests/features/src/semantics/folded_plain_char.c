/* Negative control. Both occurrences of the same C conversion agree. */
enum { folded = (char)255 < 0 };
[[rc::returns("{0} @ int<i32>")]]
int folded_plain_char(void) {
    return folded == ((char)255 < 0);
}
