"""Regression tests for references to private Lean declarations."""
from pathlib import Path
import unittest
from unittest.mock import patch

if __package__:
    from . import missing_imports as scan
else:
    import missing_imports as scan

PROVIDER = "IPRADerivations.Matrix"
SOURCE = """
namespace OrbitWitness
private def selectedParam := 0
@[simp] private theorem split' : True := trivial
private abbrev foo := 0
theorem quadForm_add_split : True := trivial
/- private theorem old : True := trivial -/
private def phaseSlope_aux := 0
end OrbitWitness
"""


class PrivateOpens(unittest.TestCase):
    def check(self, source, bad):
        refs = list(scan.private_opens("Client", source))
        with patch.object(scan, "source", return_value=SOURCE) as read:
            errors = list(scan.private_errors(Path("Lean"), {PROVIDER: []}, refs))
            self.assertEqual(errors, bad)
            self.assertEqual(read.call_count, int(any(r[0] == PROVIDER for r in refs)))

    def test_multiline(self):
        self.check("""  open private foo
    OrbitWitness.selectedParam from
    IPRADerivations.Matrix
open /- two tokens -/
  private split' from IPRADerivations.Matrix
""", [])

    def test_removed_names(self):
        self.check("""-- open private bogus from IPRADerivations.Gone
open private foo old -- trailing comment
  quadForm_add_split phaseSlope from
  IPRADerivations.Matrix
""", ["Client:2 no private declaration of old, quadForm_add_split, phaseSlope in " + PROVIDER])

    def test_provider(self):
        self.check("""/-
open private dummy from IPRADerivations.Gone
-/
open private external from Mathlib.Ignore
open private phaseNumerator phaseSlope from
  IPRADerivations.Gone
""", ["Client:5 opens private phaseNumerator phaseSlope from IPRADerivations.Gone, "
       "which has no source file"])


if __name__ == "__main__":
    unittest.main()
