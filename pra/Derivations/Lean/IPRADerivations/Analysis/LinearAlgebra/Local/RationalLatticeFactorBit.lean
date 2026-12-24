import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Foundations.BooleanBits
import IPRADerivations.Foundations.BoundedInduction

/-! # A primitive recursive test for lattice column inclusion

The bounded formula compares each column label with the label of zero.
The bit is defined for all inputs, including the empty family. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded columnsIn (A G d r) as columnsInB formula_columnsInB

private def columnTest : BFm 4 := columnsInB (var 0) (var 1) (var 2) (var 3)

def columnsBit (A G d r : PTm n) := bit columnTest ![A,G,d,r]

ipra_subst columnsBit [bit_subst]

theorem columnsBit_cases (A G d r : PTm n) :
    Γ ⊢[PRAAx] Bit (columnsBit A G d r) :=
  bit_cases columnTest ![A,G,d,r]

theorem columnsBit_iff (A G d r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (columnsBit A G d r ≐ one) (columnsIn A G d r) := by
  have h := bounded_reflection (Γ := Γ) columnTest ![A,G,d,r]
  rw [columnTest,formula_columnsInB,subst_columnsIn] at h
  exact h

#print axioms formula_columnsInB
#print axioms subst_columnsBit
#print axioms columnsBit_cases
#print axioms columnsBit_iff

end LeanProofs.IPRA.Analysis.RationalCosetCode
