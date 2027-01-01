import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMask
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchOperator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchScalar

/-! # Projection with the exact Gaussian factor

Compute the adjoint from the two diagrams. Only the sign of the
imaginary part of the prime factor depends on the observation.
The same output bound works for both choices. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianMatrixEnergy (initialDim squaredGain subst_squaredGain squaredGain_adjoint_ceiling)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE_congr reflexive)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadOrthogonalProjector (adjoint)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGramProducer (ratio)
open TerminalLiftCredit (adjusted levelWidth widthProgram queryReader)
open TerminalLiftPayload.Family (info observationInput read)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalRateJetPrice (diagramClocks)
open TerminalRateSelected (certified)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t I : PTm 1)

def restriction (ε : PTm 1) :=
  let m := levelWidth s x t (nearRank x)
  let mask := chosenMask s x t
  let k := lowerWidth s x t mask
  matScale (branchScalar s x t I ε) (adjoint (branchMap s x t mask) m k) k m

def signedProjection (ε : PTm 2) :=
  below ε one (outputReader (restriction s x t I zero)) (outputReader (restriction s x t I one))

theorem signed_read (ε : PTm 2) (d : Data 1) (A T U i j h : PTm 1) :
    let w := info d A T (var 0)
    let R := read (signedProjection s x t I ε) i j h U w
    Γ ⊢[PRAAx] (R ≐ restriction s x t I zero) ⋎ (R ≐ restriction s x t I one) := by
  intro w R
  have eq : Γ ⊢[PRAAx] R ≐ below (read ε i j h U w) one
      (restriction s x t I zero) (restriction s x t I one) := by
    simp only [R,signedProjection,TerminalLiftPayload.Family.read,inst2,subst_below,one,
      PTm.subst_succ,PTm.subst_zero]
    have at_query (a : PTm 1) : Γ ⊢[PRAAx] Syn.subst
        ![TerminalLiftPayload.Family.address i j h,pairT U w] (outputReader a) ≐ a :=
      output_read _ d A T U i j h
    ipra_rw [at_query (restriction s x t I zero),at_query (restriction s x t I one)] using [subst_below]
  ipra_cases lt_or_le (read ε i j h U w) one as [pos,neg] with [eq]
  · exact .orI₁ (eq.eqTrans (of_lt _ _ pos))
  · exact .orI₂ (eq.eqTrans (of_le _ _ neg))

variable (B K L v : PTm 1) {b : PTm 1}

theorem restriction_gain (ε : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) K)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I K L)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t b I) :
    let p := adjusted s x t B I K L
    let J := scale p.H v
    Γ ⊢[PRAAx] squaredGain (restriction s x t I ε) (targetWidth s x t)
      (levelWidth s x t (nearRank x)) (ratio (top J (p.output v)) (bottom J (p.output v))) := by
  intro p J
  have price := output_price s x t B I K L v _ srcF srcG six large hB mesh clocks (le_refl _)
  have norm := branchScalar_norm s x t I ε srcF srcG six large orig cert
  have width := chosen_width s x t srcF srcG (le_trans (le_add_right _ _) large)
  ipra_rw [width] using [subst_squaredGain]
  exact squaredGain_adjoint_ceiling price.andE₁ price.andE₂ (branch_gram s x t (chosenMask s x t))
    (rationalLE_congr norm.eqSymm (.eqRefl _) (reflexive _))

theorem signed_gain (ε : PTm 2)
    (W τ a i j h U : PTm 1) (d : Data 1) (A T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) K)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I K L)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t b I)
    (rows : Γ ⊢[PRAAx] d.rows ≐ targetWidth s x t) :
    let p := adjusted s x t B I K L
    let J := scale p.H v
    let w := info d A T (var 0)
    let o := observationInput τ a x J (p.E*p.F) p.y i j h U w
    let F := read (signedProjection s x t I ε) i j h U w
    Γ ⊢[PRAAx] squaredGain F d.rows (inst2 (initialDim widthProgram (queryReader W)) p.k o)
      (ratio (top J (p.output v)) (bottom J (p.output v))) := by
  intro p J w o F
  have dim : Γ ⊢[PRAAx] inst2 (initialDim widthProgram (queryReader W)) p.k o ≐
      levelWidth s x t (nearRank x) :=
    last_width s x t B I K L W τ a J (p.E*p.F) i j h U w srcF six (le_trans (le_add_right _ _) large)
  have cap (e : PTm 1) := restriction_gain s x t I B K L v e srcF srcG six large hB mesh clocks orig cert
  have left := cap zero
  have right := cap one
  ipra_rw [rows,dim] using [subst_squaredGain]
  ipra_cases signed_read s x t I ε d A T U i j h as [plus,minus] with [left,right]
  · ipra_rw [plus] using [subst_squaredGain]
    exact left
  · ipra_rw [minus] using [subst_squaredGain]
    exact right

#print axioms signed_read
#print axioms restriction_gain
#print axioms signed_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
