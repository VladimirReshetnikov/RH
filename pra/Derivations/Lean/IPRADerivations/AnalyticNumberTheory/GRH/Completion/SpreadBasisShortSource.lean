import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicShortBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIdentityInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRotations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourceDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourceMetric

/-! # One short family spanning the ramified source

Start with the colour and determinant identities. The scalar differences
give the same spanning family at every prime. Its metric is the intrinsic
source metric, before applying any lift, projection or translation. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalCyclicAction (joint differences coordinates bound differences_cap differences_integral
  differences_joint differences_span)
open RationalIndependentColumns (columnCap)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalMatrixAlgebra (identityMat matEq matEq_symm matMul integralRect)
open TerminalSourceFamilyTable (familyAt tableSize)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c k f h a z B s p : PTm n}

def unitBasis (S q c k f z B : PTm n) :=
  scalarBasis S q c (unitClasses S q B) (unitFactors k f B) k f z B

def unitTest (p S q c k f z B : PTm n) :=
  let C := fillingPartners S q c (unitClasses S q B) B
  let Q := determinantPartners (unitFactors k f B) k f B
  scalarTest p S q c C Q k f z B

def shortSource (S q c k f z B s : PTm n) :=
  differences (scalarMoves S q c z f B) (unitBasis S q c k f z B) s f

theorem short_source_at (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (rows : Γ ⊢[PRAAx] le q (f*k)) (boxes : Γ ⊢[PRAAx] boxesByColour S c f a)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B)) :
    let G := sumMetric S q c (pw (succ z) f * B)
    let T := scalarMoves S q c z f B
    let F := unitTest p S q c k f z B
    let V := unitBasis S q c k f z B
    let W := shortSource S q c k f z B s
    Γ ⊢[PRAAx] RationalFullRankSolver.fullColumns V s s ⋏
      joint T s (succ z) f W s ⋏
      columnCap G W s s (bound (natCode (sourceBound k f h a)) f) ⋏
      integralRect p (matMul F W s s s) s s := by
  intro G T F V W
  have room := source_room hc ht hk hf hh rows boxes
  have base : Γ ⊢[PRAAx] le one (sourceBase k f h) := room.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have input := inputs_of_short_list hp (short_units S q c k f B base)
  have copies := repeated_inputs (pw_one_le (Common.one_le_succ z) f) input
  have tested := tested_classes hp dim room copies
  have gauge := scalar_gauges hp hc ht dim (.eqRefl T) input
  have positive := positive_sum_metric hc ht dim
  have laws := scalar_laws dim (.eqRefl T) (matEq_symm (metricGram_id_basis G s))
  ipra_rcases laws as ⟨comm,per,_,iso⟩
  exact .andI tested.andE₁ (.andI (differences_joint V comm per)
    (.andI (differences_cap positive.andE₁ positive.andE₂ comm iso tested.andE₂.andE₂.andE₁)
      (differences_integral hp gauge.andE₁ gauge.andE₂ tested.andE₂.andE₂.andE₂)))

theorem short_source_span {X l : PTm n}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (full : Γ ⊢[PRAAx] RationalFullRankSolver.fullColumns (unitBasis S q c k f z B) s s)
    (hx : Γ ⊢[PRAAx] joint (scalarMoves S q c z f B) s (succ z) f X l) :
    let V := unitBasis S q c k f z B
    let T := scalarMoves S q c z f B
    let W := shortSource S q c k f z B s
    Γ ⊢[PRAAx] matEq (matMul W (coordinates T V s (succ z) f X l) s s l) X s l := by
  have laws := RationalBlockProjection.rotation_laws z f B _ dim
  exact differences_span (Common.one_le_succ z) laws.andE₁ full hx

#print axioms short_source_at
#print axioms short_source_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
