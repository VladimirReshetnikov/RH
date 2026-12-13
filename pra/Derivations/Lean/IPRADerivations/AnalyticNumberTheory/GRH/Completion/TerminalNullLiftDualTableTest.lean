import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTableFlip
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRadix

/-! Apply the scaled transpose theorem to the live slot words of a filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (coefficient)
open ReplayLinear (commonOrder dualColumn dualTest)
open GaussianRationalHorner (qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualMatrix (a : FamilyNetwork 1) (P R U b d : PTm 1) : PTm 3 :=
  let N := slotCount a.Q b
  LiftSubst.matrix a.p a.degree a.S P (flipMatrix R N U) d N U

def columnTest (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (P R U b S V r J : PTm 1) (T : PTm 2) : Prop :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let K := commonOrder a.p d J T
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ Ω →
    (dualColumn a.p K a.degree d U i J T (dualMatrix a P R U b d) ≐ sequence zero a.degree zero) ∈ Ω

theorem dual_test {M : PRAModel} {x : M.V}
    (step : ∀ (Δ : List (Fm PTm 1)) (p F S H M L d N U a b : PTm 1),
      (Δ ⊢[PRAAx] prime p) → (Δ ⊢[PRAAx] le one F) → (Δ ⊢[PRAAx] adjoint M L N U) →
      (Δ ⊢[PRAAx] degreeWord d N a d) → (Δ ⊢[PRAAx] degreeWord d U b d) →
      (Δ ⊢[PRAAx] balanced p F S H M L d N U a b))
    (a : FamilyNetwork 1) (P R U b S V r J : PTm 1) (T : PTm 2)
    (hp : prime a.p ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (vanish : columnTest a (theory M x) P R U b S V r J T) :
    dualTest a (theory M x) P R U b S V r J T (dualMatrix a P R U b (traceHeightSum V r r)) := by
  intro i hi live degree
  refine ⟨?_,vanish i hi live degree⟩
  intro j _ wj
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  have nz : neg (coefficient (slotFilling b S V r) r d i ≐ qzero) ∈ theory M x := live
  have ctx := prepend hp (prepend layout (prepend nz (prepend wj
    (by simp [Uses] : Uses (theory M x) []))))
  have radix := Blend.slot_radix a.Q b S V r i (item ctx 1) (item ctx 2)
  have wi := MinorSubst.digit_word d N i radix.andE₁ radix.andE₂
  have eq := step _ a.p a.degree a.S P R (flipMatrix R N U) d N U i j
    (item ctx 0) (a.positive (item ctx 0)) (adjoint_flip _ _ _) wi (item ctx 3)
  simp only [dualMatrix,LiftSubst.matrix_at,slot_inst]
  exact close (maximal M x) ctx eq

#print axioms dual_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
