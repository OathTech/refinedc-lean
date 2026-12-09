import CaesiumHarness.Cli

/-- The upstream executable links no frontend extension. -/
def main (args : List String) : IO UInt32 := CaesiumHarness.Cli.main args
