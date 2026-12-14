import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.SumTranspose

/-! # Expand each contribution to a resolved form as a sum over coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def gramCell : PTm 2 :=
  let h := fstT (var 1)
  let u := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let d := fstT (sndT (sndT x))
  let w := sndT (sndT (sndT x))
  jetAct (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (gramTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT d) (fstT w) (sndT w) u (var 0) h)
    (entry (sndT d) (var 0))

theorem gram_cell_at (p F R S N t M Z W e h u v : PTm n) :
    Γ ⊢[PRAAx] inst2 gramCell v (pairT h (pairT u (pairingData p F R S N t M Z W e))) ≐
      jetAct p F R S N (gramTerm p F R S M W e u v h) (entry Z v) := by
  ipra_eval [gramCell,pairingData,subst_jetAct,subst_gramTerm,subst_entry]

theorem gram_row_sum (p F R S N t M Z W e h u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] formContribution p F R S N t M Z W e h u ≐
      jetSum gramCell p F N t (pairT h (pairT u (pairingData p F R S N t M Z W e))) := by
  have pos := le_trans Common.one_le_two hp
  refine jet_sum_action formBody gramCell _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hv] with [hp,hF,hR,pos] using [subst_formData,subst_pairingData,subst_entry,subst_coeffPower,pw]
  refine Prf.eqTrans ?_ (gram_cell_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqSymm
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (form_at _ _ _ _ _ _ _ _)).eqTrans
    (jet_act_pair _ _ _ _ _ _ _ _ hp hF hR)

theorem gram_rows (p F R S N t M Z W e m u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] resolvedForm p F R S N t M Z W e m u ≐
      nestedSum gramCell p F N m t (pairT u (pairingData p F R S N t M Z W e)) := by
  refine nested_sum_of_rows contributionBody gramCell _ _ _ _ _ _ _ ?_
  ipra_enter [_hh] with [hp,hF,hR] using [subst_pairingData,pw]
  exact (contribution_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (gram_row_sum _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR)

#print axioms gram_cell_at
#print axioms gram_row_sum
#print axioms gram_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
