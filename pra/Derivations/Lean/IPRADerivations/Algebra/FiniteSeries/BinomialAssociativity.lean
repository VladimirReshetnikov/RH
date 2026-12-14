import IPRADerivations.Algebra.FiniteSeries.Associativity
import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Algebra.FiniteSeries.BoundedTriangles
import IPRADerivations.Combinatorics.BinomialDisjoint

/-! # Exchange the two outer factors of an iterated binomial convolution

The two binomial weights count disjoint choices of sizes i and j.
On each diagonal through m, exchanging those choices preserves their
product. The unweighted coefficient exchange is the ordinary one for
Cauchy convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden binom_disjoint)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def binomialProductBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  binomialConvolution f g (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

theorem binomial_product_at (f g : PTm 2) (q F R S x y m : PTm n) :
    Γ ⊢[PRAAx] inst2 (binomialProductBody f g) m (productData q F R S x y) ≐
      binomialConvolution f g q F R S x y m := by
  ipra_eval [binomialProductBody,productData,subst_binomialConvolution]

private def tripleWeight (t : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let j := var 0
  let d := sndT (var 1)
  let a := fstT (fstT d)
  let m := sndT (sndT (sndT d))
  coeffScale (fstT a) (sndT a) (binom m i * binom (monus m i) j) t

private theorem triple_weight_at (t : PTm 2) (q F R S x y z m i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (tripleWeight t) j (pairT i (tripleData q F R S x y z m)) ≐
      coeffScale q F (binom m i * binom (monus m i) j)
        (inst2 t j (pairT i (tripleData q F R S x y z m))) := by
  ipra_eval [tripleWeight,tripleData,subst_coeffScale,binom,bden,Analysis.Products.fact]

def binomialTriple (f g h : PTm 2) : PTm 2 := tripleWeight (tripleBody f g h)

private theorem binomial_triple_exchange (f g h : PTm 2) (q F R S x y z m i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (bound : Γ ⊢[PRAAx] le (i+j) m) :
    Γ ⊢[PRAAx] inst2 (binomialTriple f g h) j (pairT i (tripleData q F R S x y z m)) ≐
      inst2 (binomialTriple g f h) i (pairT j (tripleData q F R S y x z m)) := by
  unfold binomialTriple
  refine (triple_weight_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (triple_weight_at _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [binom_disjoint bound] using [subst_coeffScale]
  exact scalar_right_congr _ _ _ (triple_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR)

private theorem binomial_diagonal (f g h : PTm 2) (q F R S x y z m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ht : Γ ⊢[PRAAx] le t m) :
    Γ ⊢[PRAAx] diagonalSum (binomialTriple f g h) q F (tripleData q F R S x y z m) t ≐
      diagonalSum (binomialTriple g f h) q F (tripleData q F R S y x z m) t := by
  unfold diagonalSum
  refine fold_reverse _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR,ht] using [subst_triData,subst_tripleData,pw]
  have live := Common.le_of_lt_succ hi
  refine (diagonal_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (diagonal_at _ _ _ _ _ _).eqSymm)
  ipra_rw [Common.monus_monus_of_le live] using [subst_inst2]
  exact binomial_triple_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR
    (le_congr (eq_add_of_le live) (.eqRefl _) ht)

theorem binomial_triple_transpose (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] triangle (binomialTriple f g h) q F (tripleData q F R S x y z m) m ≐
      triangle (binomialTriple g f h) q F (tripleData q F R S y x z m) m := by
  refine triangle_by_diagonal_upto _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  unfold diagonalsThrough
  ipra_enter [ht] with [hq,hF,hR] using [subst_diagonalSum,subst_tripleData,pw]
  exact binomial_diagonal _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ht

private theorem binomial_row (f g h : PTm 2) (q F R S x y z m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffScale q F (binom m i)
      (coeffMul q F R S (inst2 f i x) (binomialConvolution g h q F R S y z (monus m i))) ≐
      coeffSum (binomialTriple f g h) q F (succ (monus m i))
        (pairT i (tripleData q F R S x y z m)) := by
  unfold binomialConvolution binomialTriple
  refine fold_action _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hj] with [hq,hF] using [subst_crossData,subst_tripleData,subst_inst2,binom,bden,Analysis.Products.fact]
  refine Prf.eqTrans ?_ (triple_weight_at _ _ _ _ _ _ _ _ _ _ _).eqSymm
  refine (scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _)
    (binomial_cross_at g h _ _ _ _ _ _ _ _)).eqTrans (coeff_scalar_right _ _ _ _ _ _ _ hq hF))).eqTrans ?_
  exact (scale_mul _ _ _ _ _ hq).eqTrans
    (scalar_right_congr _ _ _ (triple_at f g h _ _ _ _ _ _ _ _ _ _).eqSymm)

theorem binomial_triangle (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] binomialConvolution f (binomialProductBody g h) q F R S x (productData q F R S y z) m ≐
      triangle (binomialTriple f g h) q F (tripleData q F R S x y z m) m := by
  unfold binomialConvolution triangle
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq,hF] using [subst_crossData,subst_productData,subst_triData,subst_tripleData]
  refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (tri_at _ _ _ _ _ _).eqSymm)
  exact (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (binomial_product_at g h _ _ _ _ _ _ _))).eqTrans (binomial_row f g h _ _ _ _ _ _ _ _ _ hq hF)

theorem binomial_left_comm (f g h : PTm 2) (q F R S x y z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] binomialConvolution f (binomialProductBody g h) q F R S x (productData q F R S y z) m ≐
      binomialConvolution g (binomialProductBody f h) q F R S y (productData q F R S x z) m := by
  have pos := le_trans Common.one_le_two hq
  exact (binomial_triangle f g h _ _ _ _ _ _ _ _ pos hF).eqTrans
    ((binomial_triple_transpose f g h _ _ _ _ _ _ _ _ hq hF hR).eqTrans
      (binomial_triangle g f h _ _ _ _ _ _ _ _ pos hF).eqSymm)

#print axioms binomial_product_at
#print axioms binomial_triple_transpose
#print axioms binomial_triangle
#print axioms binomial_left_comm

end LeanProofs.IPRA.Algebra.FiniteSeries
