import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorAmplitude
import IPRADerivations.Foundations.FiniteQuotient

/-! # Common dimensions for a family of products of minors

Use a shared parameter x for the number and sizes of the minors.
Neither the row i nor the summand j affects the degree budget or
the initial weight of the product. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.PairedSum (sndB inst2_sndB)
open LeanProofs.IPRA.Foundations.FiniteQuotient (congrInst1)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b N : PTm 2} {K : PTm 1} {x : PTm n}

def shared (f : PTm 2) := sndB (sndB f)
def count (K : PTm 1) : PTm 1 := inst1 K (sndT (sndT (var 0)))

theorem shared_at (f : PTm 2) (j i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (shared f) t (datum j i x) ≐ inst2 f t x := by
  rw [shared,inst2_sndB,inst2_sndB]
  exact congrInst2 f (.eqRefl t) (snd_pair j (pairT i x)).sndE

theorem count_at (K : PTm 1) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (count K) (datum j i x) ≐ inst1 K x := by
  change Γ ⊢[PRAAx] Syn.subst ![datum j i x] (inst1 K (sndT (sndT (var 0)))) ≐ _
  rw [subst_inst1,subst_sndT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  exact congrInst1 K (snd_pair j (pairT i x)).sndE

theorem shared_fits (j i : PTm n) (h : Γ ⊢[PRAAx] fits b N (inst1 K x) x) :
    Γ ⊢[PRAAx] fits (shared b) (shared N) (inst1 (count K) (datum j i x)) (datum j i x) := by
  unfold fits
  ipra_enter [ht] with [h]
  ipra_scope t sh Δ shifting [j,i,x]
  have fit := fits_at h (lt_congr (.eqRefl t) (count_at K j' i' x') ht)
  have base := shared_at (Γ := Δ) b j' i' x' t
  exact .andI (le_congr (.eqRefl _) base.eqSymm fit.andE₁)
    (le_congr (shared_at _ _ _ _ _).eqSymm base.eqSymm fit.andE₂)

theorem shared_sum (f : PTm 2) (K : PTm 1) (j i x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (shared f)) (inst1 (count K) (datum j i x)) (datum j i x) ≐
      ap2 (sumF f) (inst1 K x) x := by
  refine (congrAp2 _ (count_at K j i x) (.eqRefl _)).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_ht]
  exact shared_at _ _ _ _ _

theorem shared_degree (b N : PTm 2) :
    degree (shared b) (shared N) = shared (degree b N) := by simp only [shared,sndB,subst_degree]

theorem shared_weight (δ N : PTm 2) :
    initialWeight (shared δ) (shared N) = shared (initialWeight δ N) := by simp only [shared,sndB,subst_initialWeight]

#print axioms shared_at
#print axioms count_at
#print axioms shared_fits
#print axioms shared_sum
#print axioms shared_degree
#print axioms shared_weight

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
