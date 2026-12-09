#include <stdint.h>

//@rc::import packet_model from proofs.src.packet

typedef struct [[rc::parameters("model : PacketModel")]]
               [[rc::refined_by("ids : {List PacketID}")]]
               [[rc::typedef("packet_list : {maybe2_cons ids} @ optionalO<λ (id, tail). &own<...>>")]]
packet_node {
  [[rc::field("{(model.identifyType id : Int)} @ int<u32>")]]
  uint32_t tag;
  [[rc::field("tail @ packet_list<model>")]]
  struct packet_node *next;
} *packet_list;

[[rc::context("model : PacketModel")]]
[[rc::parameters("p : loc", "id : PacketID", "tail : {List PacketID}")]]
[[rc::args("p @ &own<{id :: tail} @ packet_list<model>>")]]
[[rc::returns("{(model.identifyType id : Int)} @ int<u8>")]]
[[rc::ensures("own p : {id :: tail} @ packet_list<model>")]]
[[rc::lemmas("model.bounded.tag_le")]]
uint8_t packet_tag(packet_list *packets) {
  return (*packets)->tag;
}

[[rc::context("model : PacketModel")]]
[[rc::instantiate("model := model")]]
[[rc::parameters("p : loc", "id : PacketID", "tail : {List PacketID}")]]
[[rc::args("p @ &own<{id :: tail} @ packet_list<model>>")]]
[[rc::returns("{(model.identifyType id : Int)} @ int<u8>")]]
[[rc::ensures("own p : {id :: tail} @ packet_list<model>")]]
uint8_t call_packet_tag(packet_list *packets) {
  return packet_tag(packets);
}

[[rc::context("classify : {PacketID → Nat}",
              "_bound : {ByteBound classify}")]]
[[rc::parameters("id : PacketID")]]
[[rc::args("{(classify id : Int)} @ int<u32>")]]
[[rc::returns("{(classify id : Int)} @ int<u8>")]]
[[rc::lemmas("_bound.tag_le")]]
uint8_t narrow_tag(uint32_t tag) {
  return tag;
}
