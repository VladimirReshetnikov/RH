import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialTransform
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWeightedExchange

/-! # Swapping the two selections in a nested binomial sum

The i-th row is a transform of degree m−i. Extending every row to
length m+1 lets us exchange the two sums on a square. Disjoint
selection gives the weight equality even outside the triangle. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteFubini (row)
open GaussianRationalFubini (rowBody row_entry)
open RationalWeightedExchange (sameColumn)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def triangle (A : PTm 3) : PTm 3 :=
  multiply (coeff (monus (fstT (var 2)) (var 0)) (var 1))
    (inst3 A (var 0) (var 1) (sndT (var 2)))

theorem triangle_at (A : PTm 3) (m i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (triangle A) i j (pairT m x) ≐
      multiply (coeff (monus m i) j) (inst3 A i j x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT m x] (triangle A) ≐ _
  simp only [triangle,subst_multiply,subst_coeff,PTm.subst_monus,subst_inst3,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val]
  exact multiply_congr (coeff_congr (congrMonus (fst_pair m x) (.eqRefl i)) (.eqRefl j))
    (congrInst3 A (.eqRefl i) (.eqRefl j) (snd_pair m x))

theorem triangle_row (A : PTm 3) (m i x : PTm n) :
    Γ ⊢[PRAAx] row (triangle A) i (succ m) (pairT m x) ≐
      transform (rowBody A) (monus m i) (pairT i x) := by
  refine Prf.eqTrans (RationalKernel.sum_eq _ _ _ _ _ ?_)
    (extend (rowBody A) (pairT i x) (Common.monus_le_self m i))
  ipra_enter [_hj] using [subst_pairT]
  ipra_scope j _ _ shifting [m,i,x]
  rw [← GaussianRationalFubini.row_body_at]
  exact ipra_chain [row_entry (triangle A) i' j (pairT m' x'),
    triangle_at A m' i' j x', multiply_congr (.eqRefl _) (row_entry A i' j x').eqSymm,
    ← term_at (rowBody A) _ _ _]

def transformedRows (A : PTm 3) (f : PTm 2) (m z x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift m)) ⟶ inst2 f (var 0) (Syn.shift x) ≐
    transform (rowBody A) (monus (Syn.shift m) (var 0)) (pairT (var 0) (Syn.shift z)))
ipra_subst transformedRows [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_transform,subst_pairT]

private theorem weighted_rows (A : PTm 3) (f : PTm 2) (m z x : PTm n)
    (h : Γ ⊢[PRAAx] transformedRows A f m z x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 (termBody f) (var 0) (Syn.shift (pairT m x)) ≐
        multiply (inst2 weights (var 0) (Syn.shift m))
          (row (triangle A) (var 0) (Syn.shift (succ m)) (Syn.shift (pairT m z)))) := by
  unfold transformedRows at h
  ipra_enter [hi] using [subst_pairT]
  exact ipra_chain [term_at f _ _ _,
    multiply_congr (weights_at _ _).eqSymm
      ((h.allOpen.wk.impE hi).eqTrans (triangle_row A _ _ _).eqSymm)]

def transposeAt (A B : PTm 3) (m z t j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift m)) ⟶
    inst3 A (var 0) (Syn.shift j) (Syn.shift z) ≐ inst3 B (Syn.shift j) (var 0) (Syn.shift t))
ipra_subst transposeAt [Syn.subst_shift,Syn.shift_subst,subst_inst3]

private theorem same (A B : PTm 3) (m z t j : PTm n)
    (h : Γ ⊢[PRAAx] transposeAt A B m z t j) :
    Γ ⊢[PRAAx] sameColumn (triangle A) (triangle B) weights weights
      (succ m) (pairT m z) (pairT m t) m m j := by
  unfold sameColumn
  unfold transposeAt at h
  ipra_enter [hi] using [subst_pairT]
  exact ipra_chain [
    multiply_congr (weights_at _ _) (triangle_at A _ _ _ _),
    disjoint_scaled _ _ _ _ _ (h.allOpen.wk.impE hi),
    ← multiply_congr (weights_at _ _) (triangle_at B _ _ _ _)]

theorem exchange (A B : PTm 3) (f g : PTm 2) (m z t x y : PTm n)
    (rows : Γ ⊢[PRAAx] transformedRows A f m z x)
    (cols : Γ ⊢[PRAAx] transformedRows B g m t y)
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      transposeAt A B (Syn.shift m) (Syn.shift z) (Syn.shift t) (var 0))) :
    Γ ⊢[PRAAx] transform f m x ≐ transform g m y := by
  refine RationalWeightedExchange.exchange (triangle A) (triangle B) weights weights
    (termBody f) (termBody g) (succ m) (succ m) (pairT m z) (pairT m t) m m _ _
    (weighted_rows A f m z x rows) (weighted_rows B g m t y cols) ?_
  ipra_enter [hj] using [subst_pairT]
  exact same A B _ _ _ _ (cells.allOpen.wk.impE hj)

#print axioms triangle_at
#print axioms triangle_row
#print axioms exchange

end LeanProofs.IPRA.Analysis.RationalBinomial
