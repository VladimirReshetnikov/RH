import IPRADerivations.Foundations.KroneckerCoordinates
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Weighted degrees of exponent vectors

The dot product of a weight vector with the exponent counts
is additive under merging. A vector concentrated at a single
coordinate contributes the corresponding multiple of its weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.WeightedCounts

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.KroneckerEncoding
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (weightedCounts mergeCounts zeroCounts weighted_counts_merge weighted_counts_zero)
open private weightedCountsBody weighted_counts_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chargeBody : PTm 2 := entry (fstT (var 1)) (var 0)*entry (sndT (var 1)) (var 0)
def charge (C A a : PTm n) := ap2 (sumF chargeBody) a (pairT C A)
ipra_subst charge

theorem charge_at (C A i : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeBody i (pairT C A) ≐ entry C i*entry A i := by
  ipra_eval [chargeBody,subst_entry]

def labelWeight : PTm 2 := entry (var 1) (var 0)

theorem label_at (C i : PTm n) : inst2 labelWeight i C = entry C i := by
  simp only [labelWeight,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem charge_weights (C A n' : PTm n) :
    Γ ⊢[PRAAx] charge C A n' ≐ weightedCounts labelWeight A C n' := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_i] using [subst_pairT]
  refine (charge_at _ _ _).eqTrans (Prf.eqTrans ?_ (weighted_counts_body_at _ _ _ _).eqSymm)
  rw [label_at]
  exact mul_comm _ _

theorem charge_merge (C A B N : PTm n) :
    Γ ⊢[PRAAx] charge C (mergeCounts A B N) N ≐ charge C A N + charge C B N :=
  (charge_weights _ _ _).eqTrans ((weighted_counts_merge labelWeight _ _ _ _).eqTrans
    (congrAdd (charge_weights _ _ _).eqSymm (charge_weights _ _ _).eqSymm))

theorem charge_empty (C N : PTm n) : Γ ⊢[PRAAx] charge C (zeroCounts N) N ≐ zero :=
  (charge_weights _ _ _).eqTrans (weighted_counts_zero labelWeight _ _)

theorem point_entry (C x q i : PTm n) :
    Γ ⊢[PRAAx] entry C i * (eqb x i * q) ≐ eqb x i * (q * entry C x) := by
  ipra_cases (eq_or_ne x i) as [h,ne]
  · ipra_rw [h] using [subst_entry]
    ipra_ring
  · ipra_rw [eqb_of_ne ne]
    ipra_ring

theorem charge_point (C N x q : PTm n) (hx : Γ ⊢[PRAAx] lt x N) :
    Γ ⊢[PRAAx] charge C (pointPowers N x q) N ≐ q * entry C x := by
  apply sum_point _ _ _ _ _ hx
  ipra_enter [hi] using [subst_pairT,subst_pointPowers,subst_entry]
  refine (charge_at _ _ _).eqTrans ((congrMul (.eqRefl _) (point_powers_at _ _ _ _ hi)).eqTrans ?_)
  exact point_entry _ _ _ _

#print axioms charge_at
#print axioms charge_weights
#print axioms charge_merge
#print axioms charge_empty
#print axioms point_entry
#print axioms charge_point

end LeanProofs.IPRA.Foundations.WeightedCounts
