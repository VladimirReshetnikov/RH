import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNaturalCancellation

/-! # Coordinates of a rational multiple of the arithmetic trace

The factor two compensates for choosing one member of each
conjugate pair. The additional factor c allows a change of basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize subst_normalize integerCode)
open RationalNaturalFractions (clear_normalize)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (P c k : PTm n) := normalize (signed P k) (two*c)

ipra_subst coordinate [subst_normalize,subst_signed,two,one]

theorem clear_coordinate (P k : PTm n) {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] multiply (natCode (two*c)) (coordinate P c k) ≐ integerCode (signed P k) :=
  clear_normalize _ (Common.one_le_two_mul _ hc)

#print axioms subst_coordinate
#print axioms clear_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
