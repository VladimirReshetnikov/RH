import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionRows

/-! The class permutation compiled as a selector carries the entire ambient matrix. The only bound on the coordinate dimension is positivity of the block width. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open SpreadRestriction (select subst_select select_at image)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedUnitary (carries isometry subst_isometry)
open SpreadTranslatedTable (translate subst_translate)
open SpreadMatrixTrace (same)
open TerminalLatticeSample (packetProgram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isometry_at (r s : PTm 2) (θ : PTm 1) (K C g y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (size : Γ ⊢[PRAAx] target y ≐ K*C)
    (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] boundedLeftInverse r s C (pairT g y))
    (f : Γ ⊢[PRAAx] boundedLeftInverse s r C (pairT g y)) :
    Γ ⊢[PRAAx] isometry (inst2 (operator r θ) g y) (K*C) := by
  ipra_rw [operator_at r θ _ _ g y key size] using [subst_isometry]
  exact isometry_of_inverse _ _ _ _ (lift_inverse r s _ _ _ hk e) (lift_inverse s r _ _ _ hk f)

theorem carry_at (P : PTm 3) (r s : PTm 2) (θ : PTm 1) (K C d g h u y t j : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] boundedLeftInverse r s C (pairT g y))
    (f : Γ ⊢[PRAAx] composes r C g h u y)
    (ht : Γ ⊢[PRAAx] lt t (K*C)) (hj : Γ ⊢[PRAAx] lt j d) :
    let T := packetProgram (byClass P r) θ
    let U := select (lift r) (K*C) (K*C) (pairT K (pairT g y))
    Γ ⊢[PRAAx] cell (translate T (K*C) d h y) t j ≐
      cell (rightMap U (translate T (K*C) d u y) (K*C) (K*C) d) t j := by
  dsimp only
  have a := (image _ _ _ _ _ _ (lift_inverse r s K C _ hk e) ht).andE₁
  refine Prf.eqTrans ?_ (select_at _ _ _ _ _ _ _ _ ht hj a).eqSymm
  refine transport _ _ _ _ _ _ _ _ _ _ _ _ key ht a hj hj ?_
    (coordinates r K (pairT g y) t hk).andE₂.eqSymm
  exact (class_at P r _ _ _ _).eqTrans ((congrInst3 P (compose_at r _ _ _ _ _ _ _ hk ht f)
    (.eqRefl _) (.eqRefl _)).eqTrans (class_at P r _ _ _ _).eqSymm)

theorem carry (P : PTm 3) (r s : PTm 2) (θ : PTm 1) (K C d g h u y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (size : Γ ⊢[PRAAx] target y ≐ K*C)
    (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] boundedLeftInverse r s C (pairT g y))
    (f : Γ ⊢[PRAAx] composes r C g h u y) :
    Γ ⊢[PRAAx] carries (packetProgram (byClass P r) θ) (operator r θ) (K*C) d g h u y := by
  unfold carries
  ipra_rw [operator_at r θ _ _ g y key size] using [SpreadMatrixTrace.subst_same,subst_rightMap]
  unfold same SpreadMatrixTrace.row
  ipra_enter [ht,hj] with [key,hk,e,f] using [subst_cell,subst_select,subst_translate,
    subst_rightMap,subst_block,subst_boundedLeftInverse,subst_composes]
  exact carry_at P r s θ _ _ _ _ _ _ _ _ _ key hk e f ht hj

#print axioms isometry_at
#print axioms carry_at
#print axioms carry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
