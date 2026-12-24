import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalIndicator
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SortedReciprocalSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalGapEndpoints

/-! # Bounding all reciprocal prefixes by complete size counts

The rank bound i < C u(i) charges at most C for a partial final
group of ties. The complete thresholds only need comparison at
sizes which actually occur. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalFiniteSum (sum)
open RationalOrderLaws (rationalLE_of_add_nonneg)
open RationalRepresentationOrder (natCode_nonneg_rat)
open RationalSumSegments (sum_congr)
open RationalTwoSidedGap (gap transport with_endpoints)
open ReciprocalThreshold (layer)

def thresholdGap (M : PRAModel) (x : M.V) (u a b : PTm 2) (K H : PTm 1) : Prop :=
  ∀ i, lt i K ∈ theory M x →
    let m := pred (inst2 u i (var 0))
    gap (sum (layer a u) m (pairT K (var 0))) (sum (layer b u) m (pairT K (var 0)))
      (fraction H one) ∈ theory M x

private theorem zero_gap {n : ℕ} {Γ : List (Fm PTm n)} {k : PTm n}
    (F G : PTm 2) (z Z : PTm n) (empty : Γ ⊢[PRAAx] k ≐ zero) :
    Γ ⊢[PRAAx] gap (sum F k z) (sum G k z) (fraction Z one) := by
  have vanish (a : PTm 2) := (sum_congr a empty (.eqRefl z)).eqTrans
    (RationalFiniteSum.sum_zero a z)
  refine transport (rationalEq_of_eq (vanish F).eqSymm) (rationalEq_of_eq (vanish G).eqSymm)
    (rationalEq_refl _) (.andI ?_ ?_) <;>
    exact rationalLE_of_add_nonneg (natCode_nonneg_rat Z) (rationalEq_refl _)

variable {M : PRAModel} {x : M.V} {K k C H Z p : PTm 1} {u f g : PTm 2}

theorem sorted.indicator_gap (h : sorted M x u K)
    (size : ∀ i, lt i K ∈ theory M x → le one (inst2 u i (var 0)) ∈ theory M x)
    (rank : ∀ i, lt i K ∈ theory M x → lt i (C * inst2 u i (var 0)) ∈ theory M x)
    (full : thresholdGap M x u (indicator f p) (indicator g p) K H)
    (room : le (H+C) Z ∈ theory M x) (cut : le k K ∈ theory M x) :
    gap (sum (fraction (indicator f p) u) k (var 0))
      (sum (fraction (indicator g p) u) k (var 0)) (fraction Z one) ∈ theory M x := by
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (zero_or_succ k)) with empty | step
  · ipra_derive [empty]
    exact zero_gap _ _ _ _ empty
  have last : lt (pred k) K ∈ theory M x := ipra_fact [step,cut] => le_congr step (.eqRefl _) cut
  have value (a : PTm 2) :=
    ipra_fact [step,eq := h.decompose (indicator a p) last size] =>
      (sum_congr (fraction (indicator a p) u) step (.eqRefl (var 0))).eqTrans eq
  ipra_derive [room,pos := size _ last,lim := rank _ last,old := full _ last,
    left := value f,right := value g]
  exact transport (rationalEq_of_eq left.eqSymm) (rationalEq_of_eq right.eqSymm) (rationalEq_refl _)
    (with_endpoints old pos (le_trans (indicator_sum_le _ _ _) lim)
      (le_trans (indicator_sum_le _ _ _) lim) room)

#print axioms sorted.indicator_gap

end LeanProofs.IPRA.Analysis.BinaryDamping
