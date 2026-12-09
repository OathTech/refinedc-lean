/* Non-injective existential constraint ordering.
 * Contract: Chooses an all-zero list of the input length; length equality first.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("l : {List Int}")]]
[[rc::exists("r : {List Int}")]]
[[rc::ensures("{l.length = r.length}", "{r = List.replicate l.length (0 : Int)}")]]
#else
[[rc::parameters("l : {list Z}")]]
[[rc::exists("r : {list Z}")]]
[[rc::ensures("{length l = length r}", "{r = replicate (length l) 0}")]]
#endif
void witness_order_reversed(void) { return; }
