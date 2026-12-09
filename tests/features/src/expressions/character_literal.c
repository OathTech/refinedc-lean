/* The XML closing delimiter over an arbitrary input byte. */
#ifdef REFINEDC_LEAN
[[rc::parameters("n : Int")]]
[[rc::returns("{if n = 62 then 1 else 0} @ int<i32>")]]
#else
[[rc::parameters("n : Z")]]
[[rc::returns("{if bool_decide (n = 62) then 1 else 0} @ int<i32>")]]
#endif
[[rc::args("n @ int<u8>")]]
int character_literal(unsigned char c) {
    return c == '>';
}
