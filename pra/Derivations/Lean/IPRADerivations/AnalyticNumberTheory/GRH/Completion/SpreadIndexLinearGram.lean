import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleGramFloor
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramDenominator

/-! The degree-one reference table is exactly the table at mesh zero.
Compute its Gram denominator before selecting the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalRowElimination (shape)
open TerminalGeneratorSide (subst_reference)
open TerminalReferenceGram (reference_shape)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L r u : PTm 1)

def linearDenominator :=
  GaussianGramRank.denominator (referenceAt a L r zero zero) (a.rows*a.classes) a.columns

theorem linear_reference (ha : a.degree = one) :
    Γ ⊢[PRAAx] referenceAt a L r zero zero ≐ referenceAt a L r u zero := by
  simp only [referenceAt,rightAt,tableAt,compile,ha]
  have e := linear_pool (Γ := Γ) a.generator L zero u
  ipra_rw [e] using [subst_reference,subst_family]

theorem linear_gram_floor (ha : a.degree = one)
    (h : Γ ⊢[PRAAx] independentAt a L r zero zero) :
    Γ ⊢[PRAAx] gramFloor a L r u zero (linearDenominator a L r) := by
  have s : Γ ⊢[PRAAx] shape (referenceAt a L r zero zero) (a.rows*a.classes) a.columns :=
    reference_shape _ _ _ _ _ _ _ _ _ _ _
  exact GaussianGramRank.lower_of_equal s h (linear_reference a L r u ha)

#print axioms linear_reference
#print axioms linear_gram_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
