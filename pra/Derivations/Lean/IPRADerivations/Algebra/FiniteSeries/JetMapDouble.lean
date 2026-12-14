import IPRADerivations.Algebra.FiniteSeries.DoubleAt
import IPRADerivations.Algebra.FiniteSeries.JetMap

/-! # Transport the exceptional coefficient of a doubled series equation -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
theorem jet_map_entry_congr (f : PTm 2) (N x A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (same : Γ ⊢[PRAAx] entry A i ≐ entry B i) :
    Γ ⊢[PRAAx] entry (jetMap f N x A) i ≐ entry (jetMap f N x B) i := by
  refine (jet_map_at _ _ _ _ _ hi).eqTrans ?_
  exact (congrInst2 _ same (.eqRefl _)).eqTrans (jet_map_at _ _ _ _ _ hi).eqSymm

theorem jet_map_double_at (f : PTm 2) (Q D R S p I r s x N A B b : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (eqn : Γ ⊢[PRAAx] doubleAt Q D N A B b) :
    Γ ⊢[PRAAx] doubleAt p I N (jetMap f N x A) (jetMap f N x B) b := by
  have add := jet_map_add f Q D R S p I r s x N A A h
  unfold doubleAt
  ipra_enter [hi] with [eqn,add] using [subst_doubleAt,subst_jetMap,subst_jetAdd,subst_entry]
  have row := double_at_entry _ _ _ _ _ _ _ eqn hi
  refine Prf.andI ?_ ?_
  · ipra_enter [hit] with [add,hi,row]
    exact (entry_congr add.eqSymm (.eqRefl _)).eqTrans
      (jet_map_entry_congr _ _ _ _ _ _ hi (row.andE₁.impE hit))
  · ipra_enter [miss] with [hi,row]
    exact jet_map_entry_congr _ _ _ _ _ _ hi (row.andE₂.impE miss)

#print axioms jet_map_entry_congr
#print axioms jet_map_double_at

end LeanProofs.IPRA.Algebra.FiniteSeries
