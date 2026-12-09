#ifndef FEATURE_FOLD_MODEL_H
#define FEATURE_FOLD_MODEL_H
#include <stddef.h>
#ifdef REFINEDC_LEAN
typedef struct [[rc::parameters("cont : {RefinedType GF}")]] [[rc::refined_by("n : Int")]]
#else
typedef struct [[rc::parameters("cont : type")]] [[rc::refined_by("n : Z")]]
#endif
[[rc::typedef("fold_node : &own<...>")]] fold_node {
 [[rc::field("n @ int<i32>")]] int value;
 [[rc::field("cont")]] struct fold_node *next;
} *fold_node_t;
#endif
