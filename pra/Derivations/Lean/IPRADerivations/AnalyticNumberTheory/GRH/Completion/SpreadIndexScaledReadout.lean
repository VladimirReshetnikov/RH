import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexReadoutLift

/-! # A single nonzero scale for the lift of an arbitrary source matrix

Extend the desired values on the short basis to an integer map on
the filling space after scaling. Only the restriction to the short
basis enters the choice of multiplier. The archimedean estimate for
the multiplier is a separate question. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.LocalLift

open_ipra
open LeanProofs.IPRA.Analysis
open RationalDivision (reciprocal rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (globalScale_nonzero scaled_extension)
open RationalPrimeValuation (nonzero)
open SpreadColumnBasis (shortBasis shortRank unitReadout readoutRows sourceConditions
  unitClasses unitFactors sourceBase measured_basis basisLift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readoutScale (S q c k f z B s b Z m : PTm n) :=
  let V := shortBasis S q c k f z B s
  let r := shortRank S q c k f z B s
  let l := readoutRows S q c f z B
  let Y := matMul (unitReadout S q c k f z B) V l s r
  let T := matMul (scaleMat (reciprocal b) Z m s) V m s r
  RationalMatrixValuation.multiplier T Y m l r

theorem readout_scale_nonzero (S q c k f z B s b Z m : PTm n) :
    Γ ⊢[PRAAx] nonzero (readoutScale S q c k f z B s b Z m) :=
  globalScale_nonzero _ _ _

variable {S q c k f h a z B s b Z Z' m : PTm n}

theorem raw_of_scaled (I : Index n) (steps : Γ ⊢[PRAAx] le one (I.steps*I.b))
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s)
    (eq : Γ ⊢[PRAAx] matEq Z' (scaleMat (readoutScale S q c k f z B s b Z m) Z m s) m s) :
    Γ ⊢[PRAAx] (fromReadout I S q c k f B s).rawTests I S q c (unitClasses S q B)
      (unitFactors k f B) k f (sourceBase k f h) z B b Z' m s := by
  let V := shortBasis S q c k f z B s
  have test := scaled_extension (A := Z) (V := V) (s := s) (m := m) (c := reciprocal b)
    (measured_basis data).andE₁
  refine raw_of_readout (Z := Z') (b := b) (m := m) I steps data test.andE₂.andE₁ ?_
  dsimp only [basisLift]
  exact matEq_trans (matMul_congr_left V m s (shortRank S q c k f z B s)
    (scaleMat_congr_matEq (rationalEq_refl _) eq)) test.andE₂.andE₂

theorem scaled_tests (I : Index n) (b Z m : PTm n) (steps : Γ ⊢[PRAAx] le one (I.steps*I.b))
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s) :
    let u := readoutScale S q c k f z B s b Z m
    Γ ⊢[PRAAx] nonzero u ⋏ (fromReadout I S q c k f B s).rawTests I S q c (unitClasses S q B)
      (unitFactors k f B) k f (sourceBase k f h) z B b (scaleMat u Z m s) m s :=
  .andI (readout_scale_nonzero S q c k f z B s b Z m)
    (raw_of_scaled (Z := Z) (b := b) (m := m) I steps data
      (matEq_refl (scaleMat (readoutScale S q c k f z B s b Z m) Z m s) m s))

#print axioms readout_scale_nonzero
#print axioms raw_of_scaled
#print axioms scaled_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.LocalLift
