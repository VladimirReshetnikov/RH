import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestriction

/-! Use actual index programs for the restriction and the
translates. On the translated inputs it is enough to know
the lookup law for F at each product index. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened translated)
open SpreadClassPairing (combination subst_combination)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (read pre same subst_same)
open SpreadRestriction (inclusion subst_inclusion select subst_select select_at orthonormal)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalFiniteSum (sum_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def products (m T : PTm 2) (F V G N d z y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    let L := Syn.shift d
    let k := inst2 m (var 0) (Syn.shift z)
    lt k (Syn.shift N) ⋏ flattened (Syn.shift F)
      (rightMap (Syn.shift V) (inst2 T (var 0) (Syn.shift y)) L L L) L k)

ipra_subst products [Syn.subst_shift,Syn.shift_subst]

theorem selected_flat (m : PTm 2) (F V A G N d z g : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hg : Γ ⊢[PRAAx] lt g G)
    (hk : Γ ⊢[PRAAx] lt (inst2 m g z) N)
    (hf : Γ ⊢[PRAAx] flattened F (rightMap V A d d d) d (inst2 m g z)) :
    Γ ⊢[PRAAx] flattened (rightMap (select m G N z) F G N (d*d)) (rightMap V A d d d) d g := by
  unfold flattened
  ipra_enter [ht] with [hd,hg,hk,hf] using [subst_rightMap,subst_select,subst_slot,subst_flattened]
  have pos := Common.pos_of_one_le hd
  have hr := (div_mod_at (x := var 0) pos).andE₂
  have hj := Division.quo_lt_of_lt_mul pos ht
  refine (select_at m _ _ _ _ _ _ _ hg ht hk).eqTrans
    ((recode_congr (flat_at hf ht)).eqTrans (recode_eq _ ?_))
  exact canonical_congr (right_map_cell _ _ _ _ _ _ _ hr hj) (sum_canonical _ _ _)

theorem from_products (m T : PTm 2) (F V G N d z y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] products m T F V G N d z y) :
    Γ ⊢[PRAAx] covariance T (rightMap (select m G N z) F G N (d*d)) V G d y := by
  unfold covariance
  ipra_enter [hg] with [hd] using [subst_flattened,subst_rightMap,subst_select]
  have e := h.allOpen.wk.impE hg
  exact selected_flat m _ _ _ _ _ _ _ _ hd hg e.andE₁ e.andE₂

theorem selected_weights (r : PTm 2) (Q W S N J G u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i J) (hk : Γ ⊢[PRAAx] lt (inst2 r i u) N)
    (h : Γ ⊢[PRAAx] coincide Q (rightMap W S one G N) N (inst2 r i u)) :
    Γ ⊢[PRAAx] convolution Q (select r J N u) W S N J G i := by
  unfold convolution coincide
  ipra_enter [ha] with [hi,hk,h] using [subst_rightMap,subst_select,subst_coincide]
  refine (select_at r _ _ _ _ _ _ _ hi ha hk).eqTrans
    ((recode_congr (coincide_at h ha)).eqTrans (recode_eq _ ?_))
  exact canonical_congr (right_map_cell _ _ _ _ _ _ _ (le_refl one) ha) (sum_canonical _ _ _)

#print axioms from_products
#print axioms selected_weights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
