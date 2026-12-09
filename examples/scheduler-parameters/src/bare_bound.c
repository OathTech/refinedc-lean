#include <stdint.h>

//@rc::import packet_model from proofs.src.packet

[[rc::context("classify : {PacketID → Nat}",
              "_bound : {∀ id, (classify id : Int) < max_int u8 + 1}")]]
[[rc::parameters("id : PacketID")]]
[[rc::args("{(classify id : Int)} @ int<u32>")]]
[[rc::returns("{(classify id : Int)} @ int<u8>")]]
[[rc::tactics("liAllGoals (exact Int.le_of_lt_add_one (_bound id))")]]
uint8_t narrow_tag(uint32_t tag) {
  return tag;
}
