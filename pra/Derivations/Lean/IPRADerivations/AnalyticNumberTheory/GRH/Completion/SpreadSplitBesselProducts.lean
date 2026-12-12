import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselIndices

/-! The moment comparison with indices for the reduced group
and its products. Only the reduced group needs a left inverse.
Different translates may read the same row of F. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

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
open SpreadMatrixCompression renaming energy → massSq
open SpreadClassMass (price)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product_row (r m V T : PTm 2) (Q W F N G d u y i : PTm n) :=
  let B := inst2 V i u
  let z := pairT i u
  isometry B d ⋏
  coincide Q (rightMap W (select m G N z) one G N) N (inst2 r i u) ⋏
  products m T F B G N d z y

def product_law (r m V T : PTm 2) (Q W F N J G d u y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    product_row r m V T (Syn.shift Q) (Syn.shift W) (Syn.shift F) (Syn.shift N)
      (Syn.shift G) (Syn.shift d) (Syn.shift u) (Syn.shift y) (var 0))

ipra_subst product_row
ipra_subst product_law [Syn.subst_shift,Syn.shift_subst]

theorem products_at {r m V T : PTm 2} {Q W F N J G d u y i : PTm n}
    (h : Γ ⊢[PRAAx] product_law r m V T Q W F N J G d u y) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] product_row r m V T Q W F N G d u y i := by
  ipra_elim h at i with [hi] using [product_law,subst_product_row]

theorem orbit_of_products (r s m V T : PTm 2) (Q F N J G P d u y Y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] inclusion r s J N u)
    (h : Γ ⊢[PRAAx] product_law r m V T Q (weights firstRow G P) F N J G d u y)
    (hy : Γ ⊢[PRAAx] same (combination firstRow T G d P y) Y d d) :
    Γ ⊢[PRAAx] translated V (rightMap (select r J N u) (rightMap Q F N N (d*d)) J N (d*d)) Y J d u := by
  unfold translated
  ipra_enter [hi] with [hd,hr,h,hy] using [subst_rightMap,subst_flattened,subst_isometry,
    subst_same,subst_combination,subst_product_law,subst_weights,subst_inclusion,subst_select]
  have a := products_at h hi
  have k := (SpreadRestriction.image _ _ _ _ _ _ hr hi).andE₁
  have conv := selected_weights r _ _ _ _ _ _ _ _ hi k a.andE₂.andE₁
  have cov := from_products m T _ _ _ _ _ _ _ hd a.andE₂.andE₂
  exact .andI a.andE₁ (sample_row firstRow T _ _ _ _ _ _ _ _ _ _ _ _ _ hi hd conv cov hy)

theorem before_of_products (r s m U V A T : PTm 2) (G b P z d M X Q F N J u a y : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal Q N) (hr : Γ ⊢[PRAAx] inclusion r s J N u)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F N (d*d)))
    (h : Γ ⊢[PRAAx] product_law r m V T Q (weights firstRow G P) F N J G d u y)
    (he : Γ ⊢[PRAAx] errors A U T G d a z y) (ha : Γ ⊢[PRAAx] compressed A G P b d a M X) :
    Γ ⊢[PRAAx] before U G (coefficient b) P z d M X :=
  before_of_orbit U V G b P z d M X Q (select r J N u) F N J u hb hd hj hp
    (orthonormal r s _ _ _ hr) budget
    (orbit_of_products r s m V T _ _ _ _ _ _ _ _ _ _ hd hr h
      (identify A U T _ _ _ _ _ _ _ _ _ (le_trans (Common.one_le_succ one) hb) he ha))

#print axioms orbit_of_products
#print axioms before_of_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
