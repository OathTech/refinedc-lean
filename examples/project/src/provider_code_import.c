/* The generated code imports the model; the specification sees that same module. */
//@rc::import buffer_model from RefinedCExamples.libxml2.surface.buffer_core (for code only)
//@rc::inlined open RefinedCExamples.libxml2.surface.buffer_core.buffer_model
//@rc::context [MallocG GF]
struct _xmlBuf;

[[rc::parameters("s : bcView", "p : loc")]]
[[rc::args("p @ &own<bcBuffer<s>>")]]
[[rc::ensures("own p : bcBuffer<s>")]]
void keep_buffer(struct _xmlBuf *p) { }
