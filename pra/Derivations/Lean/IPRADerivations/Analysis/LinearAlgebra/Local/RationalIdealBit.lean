import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorBit

/-! # A primitive recursive filter for the bounded ideal search

Keep a decoded lattice if every basis action preserves it and
its index satisfies the sharper bound from the adjugate argument.
The decoder itself guarantees integrality and positive index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalIntegralAdjugate (weight subst_weight)
open RationalLevelResidue (candidate subst_candidate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded stableLattice (E A d) as stableSyntax stable_formula
  using [RationalCosetCode.formula_columnsInB]

def listed (E A d D : PTm n) := stableLattice E A d ⋏ le (weight A d) (classBound d D)

ipra_subst listed [subst_stableLattice,subst_weight,subst_classBound]

ipra_bounded listed (E A d D) as listedSyntax listed_formula using [stable_formula]

private def idealTestCode : BFm 4 := listedSyntax (var 0) (var 1) (var 2) (var 3)

def listedBit (E A d D : PTm n) := bit idealTestCode ![E,A,d,D]

ipra_subst listedBit [bit_subst]

def idealBit (E d D j : PTm n) := listedBit E (candidate (shortBound d D) d j) d D

ipra_subst idealBit [subst_listedBit,subst_candidate,subst_shortBound]

theorem idealBit_cases (E d D j : PTm n) : Γ ⊢[PRAAx] Bit (idealBit E d D j) :=
  bit_cases idealTestCode _

theorem idealBit_iff (E d D j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (idealBit E d D j ≐ one) (listed E (candidate (shortBound d D) d j) d D) := by
  have h := bounded_reflection (Γ := Γ) idealTestCode ![E,candidate (shortBound d D) d j,d,D]
  rw [idealTestCode,listed_formula,subst_listed] at h
  exact h

#print axioms stable_formula
#print axioms subst_listed
#print axioms listed_formula
#print axioms subst_listedBit
#print axioms subst_idealBit
#print axioms idealBit_cases
#print axioms idealBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
