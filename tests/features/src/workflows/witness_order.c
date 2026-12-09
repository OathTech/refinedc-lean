/* Non-injective existential constraint ordering.
 * Contract: Chooses an all-zero list of the input length; determining equality first.
 * Reference: pinned RefinedC tutorial/t02_evars.c.
 */
#ifdef REFINEDC_LEAN
[[rc::parameters("l : {List Int}")]]
[[rc::exists("r : {List Int}")]]
[[rc::ensures("{r = List.replicate l.length (0 : Int)}", "{l.length = r.length}")]]
#else
[[rc::parameters("l : {list Z}")]]
[[rc::exists("r : {list Z}")]]
[[rc::ensures("{r = replicate (length l) 0}", "{length l = length r}")]]
#endif
void witness_order(void) { return; }
