import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPattern

/-! Bound the mixed grade contribution of one ordinal by its draw.
Zero multiplicities need no slot bound at all. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private priceBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice
open TerminalNullChoice (marked neighborCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charge_congr (C N : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] TerminalJetChain.charge C x N ≐ TerminalJetChain.charge C y N := by
  ipra_rw [e] using [TerminalJetChain.subst_charge]

theorem component (A Z r I L H k : PTm n) :
    Γ ⊢[PRAAx] I * inst2 priceBody k (pairT A (pairT Z (zero * r))) +
      (L * H) * inst2 degreeBody k A ≐ entry A k * (I * entry Z k + L * H) := by
  rw [degree_body_at]
  have e : Γ ⊢[PRAAx] inst2 priceBody k (pairT A (pairT Z (zero * r))) ≐
      entry A k * (entry Z k + zero * r) := by
    ipra_eval [priceBody,subst_entry]
  ipra_rw [e]
  ipra_ring

variable (a : FamilyNetwork n)

def word (s h : PTm n) :=
  (siteAt a.directions a.marks a.counts a.forward a.inverse a.edges a.r s).priceWord
    a.p a.degree a.S a.m a.J a.N (succ h)

def extra (s t h i : PTm n) :=
  neighborCharge (entry a.marks s) (entry a.marks t) i (succ h)

theorem ordinal_bound (b D I s t h i A k : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hi : Γ ⊢[PRAAx] lt i b) (hk : Γ ⊢[PRAAx] lt k (succ h))
    (hm : Γ ⊢[PRAAx] le (marked (entry a.marks t)) (marked (entry (opposite a) s)))
    (active : (Γ ⊢[PRAAx] lt (succ h) b) ∨ (Γ ⊢[PRAAx] entry A k ≐ zero)) :
    let H := extra a s t h i
    let X := pairT A (pairT (word a s h) (zero * H))
    Γ ⊢[PRAAx] le (I * inst2 priceBody k X + (pw a.p a.J * D * H) * inst2 degreeBody k A)
      (TerminalJetChain.charge (common a b D I)
        (inst2 fibreBody k (fibreData a.Q b s h i A)) (slotCount a.Q b)) := by
  intro H X
  refine le_congr (component A (word a s h) H I _ H k).eqSymm
    (charge_congr _ _ (fibre_at _ _ _ _ _ _ _)).eqSymm ?_
  rcases active with hh | hz
  · exact le_congr (.eqRefl _)
      (charge_point _ _ _ _ (column_slot_lt _ _ _ _ _ _ hs hh hk hi)).eqSymm
      (mul_le_mul_left _ (direction_le a _ _ _ _ _ _ _ _ _ hb hs hh hk hi hm))
  · exact le_congr ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
      (.eqRefl _) (zero_le _)

#print axioms charge_congr
#print axioms component
#print axioms ordinal_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
