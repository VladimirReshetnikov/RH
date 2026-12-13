import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRing

/-! Separate a suffix of a lifted product. Both sides start with the packet unit, so the empty suffix needs no special assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open MinorAxis (sField vField subst_sField subst_vField)
open MinorSite (count subst_count)
open MinorSource (width width_zero width_succ sites sites_succ targets targets_succ
  subst_width subst_sites subst_targets join subst_join join_left join_right)
open ReplaySource (rawProduct subst_rawProduct rawData subst_rawData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def suffixEntries (f g : PTm 2) (r s x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    inst2 f (Syn.shift r + var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))
ipra_subst suffixEntries [Syn.subst_shift,Syn.shift_subst]

theorem suffix_at (f g : PTm 2) (r s x y i : PTm n)
    (h : Γ ⊢[PRAAx] suffixEntries f g r s x y) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] inst2 f (r+i) x ≐ inst2 g i y := by
  ipra_elim h at i with [hi] using [suffixEntries,subst_inst2]

theorem split_fold (f g : PTm 2) (p F S H r s x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] suffixEntries f g r s x y) :
    Γ ⊢[PRAAx] liftedProduct f p F S H (r+s) x ≐
      liftMul p F S H (liftedProduct f p F S H r x) (liftedProduct g p F S H s y) := by
  ipra_induct_upto s using [subst_liftedProduct,subst_liftMul]
  · ipra_rw [add_zero r] using [subst_liftedProduct]
    refine Prf.eqTrans ?_ (product_congr _ _ _ (.eqRefl _) (ReplaySource.initial g p F S H y).eqSymm)
    exact ((lift_comm p F S H _ _ hp hF).eqTrans (SlotEvaluation.unit_fold f p F S H r x hp hF)).eqSymm
  · ipra_step [ih,hi] with [hp,hF,h] using [subst_liftedProduct,subst_liftMul,
      subst_prime,subst_suffixEntries]
    ipra_scope i sh Δ shifting [p,F,S,H,r,x,y]
    ipra_rw [add_succ r' i] using [subst_liftedProduct]
    refine (ReplaySource.advance f _ _ _ _ _ _).eqTrans ?_
    refine (product_congr _ _ _ ih (suffix_at _ _ _ _ _ _ _ h hi)).eqTrans ?_
    exact (SlotEvaluation.assoc _ _ _ _ _ _ _ hp hF).eqTrans
      (product_congr _ _ _ (.eqRefl _) (ReplaySource.advance g _ _ _ _ _ _).eqSymm)

#print axioms suffix_at
#print axioms split_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
