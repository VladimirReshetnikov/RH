import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicePrices

/-! The cost of the actual form lists, summed over heights with the
multiplicity of each height in the two diagrams. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalNullFrame (weight)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def sourceTotalBody : PTm 2 :=
  let z := var 1
  let h := var 0
  weight (sourcePrices (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z)))
    (fstT (sndT (sndT (sndT z)))) h) (succ h) * entry (sndT (sndT (sndT (sndT z)))) h

def partnerTotalBody : PTm 2 :=
  let z := var 1
  let h := var 0
  weight (partnerPrices (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z)))
    (fstT (sndT (sndT (sndT z)))) h) (succ h) * entry (sndT (sndT (sndT (sndT z)))) h

def data (t a b M K : PTm k) := pairT t (pairT a (pairT b (pairT M K)))

def sourceTotal (t a b M K N : PTm k) := ap2 (sumF sourceTotalBody) N (data t a b M K)
def partnerTotal (t a b M K N : PTm k) := ap2 (sumF partnerTotalBody) N (data t a b M K)

ipra_subst data
ipra_subst sourceTotal
ipra_subst partnerTotal

theorem source_total_at (t a b M K h : PTm k) :
    Γ ⊢[PRAAx] inst2 sourceTotalBody h (data t a b M K) ≐
      weight (sourcePrices t a b M h) (succ h) * entry K h := by
  ipra_eval [sourceTotalBody,data]

theorem partner_total_at (t a b M K h : PTm k) :
    Γ ⊢[PRAAx] inst2 partnerTotalBody h (data t a b M K) ≐
      weight (partnerPrices t a b M h) (succ h) * entry K h := by
  ipra_eval [partnerTotalBody,data]

theorem source_total (t a b M K N : PTm k) :
    Γ ⊢[PRAAx] sourceTotal t a b M K N ≐ t * sourceSum a b M K N := by
  unfold sourceTotal sourceSum
  ipra_sum_lin on N [_hi]
  ipra_rw [source_total_at,source_weight,source_at]
  ipra_ring

theorem partner_total (t a b M K N : PTm k) :
    Γ ⊢[PRAAx] partnerTotal t a b M K N ≐ t * partnerSum a b M K N := by
  unfold partnerTotal partnerSum
  ipra_sum_lin on N [_hi]
  ipra_rw [partner_total_at,partner_weight,partner_at]
  ipra_ring

/-- Exact cost at common scale p^J for this directed edge. In particular
the ramified exponent e=0 uses the full scale on both sides. -/
theorem edge_total (p J e M M' K K' N : PTm k) (he : Γ ⊢[PRAAx] le e J) :
    let q := pw p e
    let a := oneAtSource q M M' K K' N
    let b := lowAtSource q K K' N
    Γ ⊢[PRAAx] sourceTotal (pw p (monus J e)) a b M K N +
      partnerTotal (pw p J) a b M' K' N ≐ pw p (monus J e) * deduction q M M' K K' N := by
  intro q a b
  have sc : Γ ⊢[PRAAx] pw p J ≐ q * pw p (monus J e) :=
    (congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add p e _)
  refine .eqTrans ?_ (congrMul (.eqRefl _) (cost q M M' K K' N))
  ipra_rw [source_total,partner_total,sc]
  dsimp only [a,b]
  ipra_ring

#print axioms source_total_at
#print axioms partner_total_at
#print axioms source_total
#print axioms partner_total
#print axioms edge_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
