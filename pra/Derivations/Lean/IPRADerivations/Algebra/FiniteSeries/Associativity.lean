import IPRADerivations.Algebra.FiniteSeries.Convolution
import IPRADerivations.Algebra.FiniteSeries.Triangles
import IPRADerivations.Combinatorics.FallingFactorial

/-! # Associativity of convolution by transposing coefficient triangles -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.FallingFactorial (monus_monus_add)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def tripleData (q F R S x y z m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT z m))
omit [Coefficients] in
ipra_subst tripleData

def tripleBody (f g h : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let j := var 0
  let t := sndT (var 1)
  let a := fstT (fstT t)
  let b := sndT (fstT t)
  let c := fstT (sndT t)
  let d := sndT (sndT t)
  let mul := coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
  mul (inst2 f i (fstT c))
    (mul (inst2 g j (sndT c)) (inst2 h (monus (monus (sndT d) i) j) (fstT d)))

theorem triple_at (f g h : PTm 2) (q F R S x y z m i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (tripleBody f g h) j (pairT i (tripleData q F R S x y z m)) ≐
      coeffMul q F R S (inst2 f i x)
        (coeffMul q F R S (inst2 g j y) (inst2 h (monus (monus m i) j) z)) := by
  ipra_eval [tripleBody,tripleData,subst_coeffMul,subst_inst2]
  let t := pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT z m))
  have hi := fst_pair (Γ := Γ) i t
  have data := (snd_pair (Γ := Γ) i t).sndE
  refine mul_pair_congr _ _ _ _ (congrInst2 f hi data.fstE.fstE) ?_
  refine mul_pair_congr _ _ _ _ (congrInst2 g (.eqRefl j) data.fstE.sndE) ?_
  exact congrInst2 h (congrMonus (congrMonus data.sndE.sndE hi) (.eqRefl j)) data.sndE.fstE

private theorem left_comm (q F R S A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul A (mul B C) ≐ mul B (mul A C) := by
  intro mul
  refine (coeff_mul_assoc q F R S A B C hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_mul_comm q F R S A B
    (le_trans Common.one_le_two hq) hF) (.eqRefl C)).eqTrans
    (coeff_mul_assoc q F R S B A C hq hF hR)

theorem triple_exchange (f g h : PTm 2) (q F R S x y z m i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] inst2 (tripleBody f g h) j (pairT i (tripleData q F R S x y z m)) ≐
      inst2 (tripleBody g f h) i (pairT j (tripleData q F R S y x z m)) := by
  refine (triple_at f g h _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (triple_at g f h _ _ _ _ _ _ _ _ _ _).eqSymm)
  have e : Γ ⊢[PRAAx] monus (monus m i) j ≐ monus (monus m j) i :=
    (monus_monus_add m i j).eqTrans
      ((congrMonus (.eqRefl m) (add_comm i j)).eqTrans (monus_monus_add m j i).eqSymm)
  ipra_rw [e] using [subst_coeffMul,subst_inst2]
  exact left_comm _ _ _ _ _ _ _ hq hF hR

private theorem exchange_diagonal (f g h : PTm 2) (q F R S x y z m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] diagonalSum (tripleBody f g h) q F (tripleData q F R S x y z m) t ≐
      diagonalSum (tripleBody g f h) q F (tripleData q F R S y x z m) t := by
  unfold diagonalSum
  refine fold_reverse _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_triData,subst_tripleData,pw]
  refine (diagonal_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (diagonal_at _ _ _ _ _ _).eqSymm)
  ipra_rw [Common.monus_monus_of_le (Common.le_of_lt_succ hi)] using [subst_inst2]
  exact triple_exchange f g h _ _ _ _ _ _ _ _ _ _ hq hF hR

theorem triple_transpose (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] triangle (tripleBody f g h) q F (tripleData q F R S x y z m) m ≐
      triangle (tripleBody g f h) q F (tripleData q F R S y x z m) m := by
  refine triangle_by_diagonal _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  unfold diagonalsAgree
  ipra_enter [] with [hq,hF,hR] using [subst_diagonalSum,subst_tripleData,pw]
  exact exchange_diagonal _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR

private theorem carry_row (f g h : PTm 2) (q F R S x y z m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (inst2 f i x) (cauchy g h q F R S y z (monus m i)) ≐
      coeffSum (tripleBody f g h) q F (succ (monus m i))
        (pairT i (tripleData q F R S x y z m)) := by
  unfold cauchy
  refine fold_product _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hj] using [subst_crossData,subst_tripleData,subst_inst2]
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (cross_at g h _ _ _ _ _ _ _ _)).eqTrans
    (triple_at f g h _ _ _ _ _ _ _ _ _ _).eqSymm

theorem cauchy_triangle (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] cauchy f (productBody g h) q F R S x (productData q F R S y z) m ≐
      triangle (tripleBody f g h) q F (tripleData q F R S x y z m) m := by
  unfold cauchy triangle
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq] using [subst_crossData,subst_productData,subst_triData,subst_tripleData]
  refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (tri_at _ _ _ _ _ _).eqSymm)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (product_at g h _ _ _ _ _ _ _)).eqTrans
    (carry_row f g h _ _ _ _ _ _ _ _ _ hq)

theorem cauchy_left_comm (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cauchy f (productBody g h) q F R S x (productData q F R S y z) m ≐
      cauchy g (productBody f h) q F R S y (productData q F R S x z) m := by
  have pos := le_trans Common.one_le_two hq
  exact (cauchy_triangle f g h _ _ _ _ _ _ _ _ pos).eqTrans
    ((triple_transpose f g h _ _ _ _ _ _ _ _ hq hF hR).eqTrans
      (cauchy_triangle g f h _ _ _ _ _ _ _ _ pos).eqSymm)

theorem cauchy_assoc (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cauchy (productBody f g) h q F R S (productData q F R S x y) z m ≐
      cauchy f (productBody g h) q F R S x (productData q F R S y z) m := by
  have pos := le_trans Common.one_le_two hq
  refine (cauchy_comm _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (cauchy_left_comm h f g _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · ipra_enter [_hi]
    exact .eqRefl _
  · ipra_enter [_hi] with [pos,hF] using [subst_productData]
    exact (product_at h g _ _ _ _ _ _ _).eqTrans
      ((cauchy_comm h g _ _ _ _ _ _ _ pos hF).eqTrans (product_at g h _ _ _ _ _ _ _).eqSymm)

#print axioms triple_at
#print axioms triple_exchange
#print axioms triple_transpose
#print axioms cauchy_triangle
#print axioms cauchy_left_comm
#print axioms cauchy_assoc

end LeanProofs.IPRA.Algebra.FiniteSeries
