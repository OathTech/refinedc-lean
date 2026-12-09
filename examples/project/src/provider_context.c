/* A client sees the installed ownership model and only the callee declaration. */
//@rc::import provider_api from ExampleProject.src.provider_context
//@rc::context [MallocG GF]
struct _xmlBuf;
typedef struct
[[rc::refined_by("s : bcView")]]
[[rc::typedef("buffer_box : ...")]]
buffer_box {
  [[rc::field("&own<bcBuffer<s>>")]]
  struct _xmlBuf *p;
} buffer_box_t;

[[rc::parameters("s : bcView", "p : loc")]]
[[rc::args("p @ &own<bcBuffer<s>>")]]
[[rc::ensures("own p : bcBuffer<s>")]]
void inspect(struct _xmlBuf *p);

[[rc::parameters("s : bcView", "p : loc")]]
[[rc::args("p @ &own<bcBuffer<s>>")]]
[[rc::ensures("own p : bcBuffer<s>")]]
void visit(struct _xmlBuf *p) { inspect(p); }

[[rc::returns("{0} @ int<i32>")]]
int idle(void) { return 0; }
