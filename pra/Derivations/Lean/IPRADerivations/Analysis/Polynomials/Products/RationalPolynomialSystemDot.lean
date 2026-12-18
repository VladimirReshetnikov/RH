import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialAssembly

/-! # A polynomial dot product from one rational row

The inner induction sums a block of monomials. The outer induction
then sums the blocks indexed by the rows of the input polynomial table. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalar_dot_zero)
open RationalGaussianEmbedding (embed subst_embed)
open RationalPolynomialBuffersGaussianEmbedding (subst_zeros)
open RationalPolynomialDot (dot dot_zero dot_succ subst_dot)
open RationalResidueCoordinates (coord subst_coord coord_congr subst_accumulate vanishes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t s i j b d m k r M a : PTm n}

def last (a m : PTm n) := a*m+pred m

private def body : PTm 3 :=
  let x := var 2
  let d := sndT (sndT x)
  expansion (fstT x) (last (var 1) (fstT (sndT x))) (var 0) d (succ d)

def assemble (X m d b k : PTm n) := table body b k (pairT X (pairT m d))

ipra_subst last
ipra_subst assemble [subst_table]

theorem at_row (X m d : PTm n) (ht : Γ ⊢[PRAAx] lt t b) (ha : Γ ⊢[PRAAx] lt a k) :
    Γ ⊢[PRAAx] cell (assemble X m d b k) t a ≐ expansion X (last a m) t d (succ d) := by
  refine (table_lookup body _ _ _ _ _ ht ha).eqTrans ?_
  ipra_eval [body]

theorem last_lt (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] lt a k) :
    Γ ⊢[PRAAx] lt (last a m) (k*m) :=
  index_lt ha (le_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm (le_refl _))

theorem sum_block (F X Q A : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) (hr : Γ ⊢[PRAAx] lt r M)
    (ht : Γ ⊢[PRAAx] lt t b) (hj : Γ ⊢[PRAAx] lt j k) (hs : Γ ⊢[PRAAx] le s (succ d))
    (base : Γ ⊢[PRAAx] embed (coord F m A (d+d) i) ≐
      partialSum F m X M r Q d b k j i (t*succ d)) :
    Γ ⊢[PRAAx] partialValue F m X r Q d t j i A s ≐
      partialSum F m X M r Q d b k j i (t*succ d+s) := by
  ipra_induct_upto s using [subst_partialValue,subst_partialSum]
  · ipra_rw [add_zero] using [subst_partialSum]
    exact (partial_zero _ _ _ _ _ _ _ _ hm hi).eqTrans base
  · ipra_step [ih,hu] with [hm,hi,hr,ht,hj,hs] using [subst_partialValue,subst_partialSum]
    exact partial_step _ _ _ _ hm hi hr ht hj (le_trans hu hs) ih

theorem dot_step (F X Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] lt a k)
    (ht : Γ ⊢[PRAAx] lt t b) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] embed (coord F m (dot (assemble X m d b k) Q d a j t) (d+d) i) ≐
      partialSum F m X (k*m) (last a m) Q d b k j i (t*succ d)) :
    Γ ⊢[PRAAx] embed (coord F m (dot (assemble X m d b k) Q d a j (succ t)) (d+d) i) ≐
      partialSum F m X (k*m) (last a m) Q d b k j i (succ t*succ d) := by
  have v := sum_block F X Q _ hm hi (last_lt hm ha) ht hj (le_refl (succ d)) h
  have e := dot_succ (Γ := Γ) (assemble X m d b k) Q d a j t
  unfold RationalPolynomialDot.step at e
  ipra_rw [at_row X m d ht ha] at e
  ipra_rw [succ_mul t (succ d)] using [subst_partialSum]
  exact (coord_congr F _ hm hi e).eqTrans v

theorem coordinates (F X Q d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] lt a k)
    (hj : Γ ⊢[PRAAx] lt j k) (ht : Γ ⊢[PRAAx] le t b) :
    Γ ⊢[PRAAx] embed (coord F m (dot (assemble X m d b k) Q d a j t) (d+d) i) ≐
      partialSum F m X (k*m) (last a m) Q d b k j i (t*succ d) := by
  ipra_induct_upto t using [subst_embed,subst_coord,subst_dot,subst_partialSum]
  · ipra_rw [zero_mul, dot_zero] using [subst_partialSum,subst_embed,subst_coord]
    refine Prf.eqTrans (vanishes F hm hi ?_) (scalar_dot_zero _ _ _ _).eqSymm
    ipra_enter using [subst_zeros]
    exact RationalPolynomialDot.empty _ _
  · ipra_step [ih,hu] with [hm,hi,ha,hj,ht] using
      [subst_embed,subst_coord,subst_dot,subst_assemble,subst_partialSum,subst_last]
    exact dot_step _ _ _ hm hi ha (le_trans hu ht) hj ih

theorem matrix_entry (F X Q d b : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] lt a k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] embed (coord F m (dot (assemble X m d b k) Q d a j b) (d+d) i) ≐
      embed (cell (RationalMatrixAlgebra.matMul X (system F m Q d b k) (k*m) (b*succ d) (k*m))
        (last a m) (j*m+i)) :=
  (coordinates F X Q d hm hi ha hj (le_refl b)).eqTrans
    (RationalMatrixAlgebra.matMul_cell_embedding _ _ _ _ _ _ _ (last_lt hm ha) (index_lt hj hi)).eqSymm

#print axioms matrix_entry
#print axioms coordinates
#print axioms at_row
#print axioms sum_block
#print axioms dot_step

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
