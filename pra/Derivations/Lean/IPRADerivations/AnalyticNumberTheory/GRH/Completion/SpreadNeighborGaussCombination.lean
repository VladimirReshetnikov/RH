import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussForward

/-! Compute the entries of the matrix of a frequency combination
of the actual trace components. The outer summation for a probe
runs over the ambient coordinates. Interchanging the sums gives
the forward term used by the doubled test. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

def contribution (T : PTm 2) (q b z j k ℓ : PTm n) :=
  digit q b ℓ*residue (cell (trace T ℓ z) j k) q

def terms (T : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  contribution T (fstT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

def entry (T : PTm 2) (q f b z j k : PTm n) :=
  ap2 (sumF (terms T)) f (bundle q zero b j k z)

def expanded (T : PTm 2) : PTm 3 :=
  let a := fstT (var 2)
  let b := fstT (sndT (var 2))
  let c := sndT (sndT (var 2))
  digit (fstT a) (sndT c) (var 1) *
    contribution T (fstT a) (fstT b) (sndT b) (fstT c) (var 1) (var 0)

def evaluate (T : PTm 2) (q d f b v z j : PTm n) :=
  ap2 (sumF (pB (expanded T))) d (pairT f (bundle q d b j v z))

ipra_subst contribution [subst_digit,subst_residue,subst_cell,subst_trace]
ipra_subst entry [subst_bundle]
ipra_subst evaluate [subst_bundle]

theorem terms_at (T : PTm 2) (q b z j k ℓ : PTm n) :
    Γ ⊢[PRAAx] inst2 (terms T) ℓ (bundle q zero b j k z) ≐ contribution T q b z j k ℓ := by
  ipra_eval [terms,bundle,subst_contribution]

theorem expanded_at (T : PTm 2) (q d b j v z ℓ k : PTm n) :
    Γ ⊢[PRAAx] inst3 (expanded T) ℓ k (bundle q d b j v z) ≐
      digit q v k * contribution T q b z j k ℓ := by
  ipra_eval [expanded,bundle,subst_digit,subst_contribution]

theorem column (T : PTm 2) (q d f b v z j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (expanded T)) k (pairT f (bundle q d b j v z)) ≐
      digit q v k*entry T q f b z j k := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [_hl] using [subst_bundle,subst_digit]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,expanded_at,terms_at]

theorem part (T : PTm 2) (q d b v z j ℓ : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (expanded T)) ℓ (pairT d (bundle q d b j v z)) ≐
      inst2 (Doubled.forwardBody T) ℓ (bundle q d b j v z) := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (Doubled.forward_at _ _ _ _ _ _ _ _).eqSymm)
  apply sum_scale_bounded
  ipra_enter [_hk] using [subst_bundle,subst_digit,subst_rowData,subst_trace]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,expanded_at,coefficient_at]
  unfold contribution
  ipra_ring

theorem forward (T : PTm 2) (q d f b v z j : PTm n) :
    Γ ⊢[PRAAx] evaluate T q d f b v z j ≐ Doubled.forward T q d f b v z j := by
  refine (fubini _ _ _ _).eqSymm.eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hl] using [subst_bundle]
  exact part _ _ _ _ _ _ _ _

#print axioms column

end Cofactor

#print axioms Cofactor.forward

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
