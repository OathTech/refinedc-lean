/* a branch on an uninitialised value: since cerberus-lean 03c8b4451 (upstream cee382443) the driver's `if` on an unspecified
   value is UB_CERB004_unspecified__if where the previous pin chose nondeterministically; the stepper is stuck on poison at
   IfS. The stepper record does not identify the source of the poisoned operand. */
int main(void) { int x; if (x) { x = 3; } else { x = 3; } return x; }
