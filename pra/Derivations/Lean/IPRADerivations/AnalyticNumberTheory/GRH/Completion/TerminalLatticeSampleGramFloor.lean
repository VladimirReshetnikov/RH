import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRadius
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramInverseBounds

/-! # One determinant bound for the reference test

Fix the reciprocal bound U before sampling. The same Gram determinant
estimate then supplies column independence and the upper bound on the
computed inverse. No denominator of a sampled entry enters the mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open GaussianScalarDeterminant (scalarDet)
open SpreadOrthogonalProjector (gram)
open TerminalGeneratorFilling (filling)
open TerminalReferenceGram (reference_shape)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r K J V u i U : PTm 1)

def advanceHeight :=
  framePrice (a.rows*a.classes) a.columns (referenceRadius a L K) U

def referenceGram := gram (referenceAt a L r u i) (a.rows*a.classes) a.columns

def gramFloor := le one U ⋏ lower (scalarDet (referenceGram a L r u i) a.columns) one U

theorem gram_floor_of_inverse (X H : PTm 1)
    (test : Γ ⊢[PRAAx] rightInverseTest (referenceGram a L r u i) X a.columns H) :
    Γ ⊢[PRAAx] gramFloor a L r u i (two*detCap a.columns H) :=
  .andI (Common.one_le_mul _ _ Common.one_le_two (le_add_left _ _)) (inverse_floor _ _ _ _ test)

theorem frame_of_gram (ha : Γ ⊢[PRAAx] admissible a)
    (hk : Γ ⊢[PRAAx] le one a.columns) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hu : Γ ⊢[PRAAx] le (advanceGrid a L K J V) u)
    (hv : Γ ⊢[PRAAx] le (advanceHeight a L K U) V)
    (h : Γ ⊢[PRAAx] gramFloor a L r u i U) :
    Γ ⊢[PRAAx] independentAt a L r u i ⋏ le (heightAt a L r (referenceAt a L r u i)) V := by
  let Y := referenceAt a L r u i
  have s : Γ ⊢[PRAAx] shape Y (a.rows*a.classes) a.columns := reference_shape _ _ _ _ _ _ _ _ _ _ _
  have rank := GaussianGramRank.rank_of_lower s h.andE₁ h.andE₂
  have rows := le_trans hk (le_congr rank (.eqRefl _) (rank_le_rows _ _ _))
  have caps := reference_radius a L r K J V u i ha (OrderTactics.one_le_of_mul_left rows) hx hr hf hi hu
  exact .andI rank (le_trans (height_from_determinant _ _ _ _ _ caps h.andE₁ h.andE₂) hv)

#print axioms gram_floor_of_inverse
#print axioms frame_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
