import IPRADerivations.Algebra.FiniteSeries.GapSeries
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.LacunaryGaps

/-! # Apply a gap coefficient before or after normalizing its code

The coefficient table can contain arbitrary representatives. Acting
on a power already gives a normalized result. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap_normalize (p F R S N A e j C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] gapTerm p F R S N A e j (coeffScale p F one C) ≐
      gapTerm p F R S N A e j C := by
  have pos := le_trans Common.one_le_two hp
  refine (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_act_scale _ _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_scale_one_power _ _ _ _ _ _ _ hp hF hR)

theorem gap_edge_power (p F R S N A E Λ r j i e C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] entry E i ≐ e) (hc : Γ ⊢[PRAAx] entry (entry Λ i) j ≐ C) :
    Γ ⊢[PRAAx] inst2 gapEdge i (pairT j (gapData p F R S N A E Λ r)) ≐
      jetAct p F R S N C (gapPower p F R S N A p e j) := by
  refine (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [he,hc] using [subst_gapTerm,subst_coeffScale]
  exact (gap_normalize _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans
    (gap_product _ _ _ _ _ _ _ _ _ hp hF hR).eqSymm

#print axioms gap_normalize
#print axioms gap_edge_power

end LeanProofs.IPRA.Algebra.FiniteSeries
