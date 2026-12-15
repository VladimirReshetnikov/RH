import IPRADerivations.Algebra.FiniteSeries.ProductSwap
import IPRADerivations.Foundations.RuntimePermutationInvariant

/-! # Reindexing a product of truncated series by a permutation word -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (swapWord subst_swapWord sumSwapBody swapped_digit sum_swap_body_at tau)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (data subst_data reader reader_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (horizon permutationBit digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordSorting (identityCode subst_identityCode identity_code_digit)
open LeanProofs.IPRA.Foundations.RuntimePermutationInvariant (swapInvariant atWord invariant_permutation)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def productReader (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  let m := fstT (sndT c)
  jetProduct (reader f) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) m
    (data m (var 0) (sndT (sndT c)))

private theorem product_reader_at (f : PTm 2) (q F R S N m w x : PTm n) :
    Γ ⊢[PRAAx] inst2 (productReader f) w (productData q F R S N (pairT m x)) ≐
      jetProduct (reader f) q F R S N m (data m w x) := by
  ipra_eval [productReader,productData,subst_jetProduct,subst_data]

private theorem swap_reader (f : PTm 2) (q F R S N m w x j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hj : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] jetProduct (reader f) q F R S N m (data m (swapWord m w j) x) ≐
      jetProduct (reader f) q F R S N m (data m w x) := by
  refine Prf.eqTrans ?_ (jet_product_swap (reader f) _ _ _ _ _ _ _ _ hq hF hR hj)
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hj] using [subst_data,subst_swapWord]
  ipra_scope i sh Δ shifting [m,w,x,j]
  refine (reader_at f m' (swapWord m' w' j') x' i).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_swap_body_at (reader f) j' i (data m' w' x')).eqSymm
  exact (congrInst2 f (swapped_digit m' w' j' i hj hi) (.eqRefl x')).eqTrans
    (reader_at f m' w' x' (tau j' i)).eqSymm

theorem jet_product_permutation (f g : PTm 2) (q F R S N m w x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (ok : Γ ⊢[PRAAx] permutationBit m w ≐ one)
    (perm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 g (var 0) (Syn.shift y) ≐
        inst2 f (digit (Syn.shift m) (Syn.shift w) (var 0)) (Syn.shift x))) :
    Γ ⊢[PRAAx] jetProduct g q F R S N m y ≐ jetProduct f q F R S N m x := by
  have swap : Γ ⊢[PRAAx] swapInvariant (productReader f) m (productData q F R S N (pairT m x)) := by
    unfold swapInvariant atWord
    ipra_enter [hj] with [hq,hF,hR] using [subst_productData,pw]
    refine (product_reader_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact (swap_reader _ _ _ _ _ _ _ _ _ _ hq hF hR hj).eqTrans
      (product_reader_at _ _ _ _ _ _ _ _ _).eqSymm
  have eq := invariant_permutation _ _ _ _ swap hw ok
  refine Prf.eqTrans ?_ (Prf.eqTrans (product_reader_at _ _ _ _ _ _ _ _ _).eqSymm (eq.eqTrans ?_))
  · refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_data]
    exact (perm.allOpen.wk.impE hi).eqTrans (reader_at _ _ _ _ _).eqSymm
  refine (product_reader_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_data,subst_identityCode]
  ipra_scope i sh Δ shifting [m,x]
  exact (reader_at f m' (identityCode m') x' i).eqTrans
    (congrInst2 f (identity_code_digit m' i hi) (.eqRefl x'))

#print axioms jet_product_permutation

end LeanProofs.IPRA.Algebra.FiniteSeries
