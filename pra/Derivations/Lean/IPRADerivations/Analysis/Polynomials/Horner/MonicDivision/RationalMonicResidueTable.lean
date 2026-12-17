import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueDeterminant
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialMatrix

/-! # Residues of rational polynomial tables

Read coefficients at their declared widths. Congruence survives
rectangular dot products, crossed Gram matrices and the embedding
of the resulting square in the determinant algorithm. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMonicResidues

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialBuffersGaussianEmbedding (added added_embedded_entries)
open RationalPolynomialDeterminantTermsGaussianEmbedding
  (coefficients_congr embedded_entries_to_codes embeddedTable table_cell subst_embeddedTable)
open RationalPolynomialDot (dot dot_zero dot_succ subst_dot)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open RationalPolynomialMatrix (cross cross_lookup subst_cross)
open RationalPolynomialProductGaussianEmbedding (product product_embedded_entries)
open RationalScalarRows (same_remainders)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (F m A d : PTm n) := reduce F m (coefficients A (succ d)) d

ipra_subst image [subst_reduce,subst_coefficients]

theorem image_congr {F m A B d : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] image F m A d ≐ image F m B d :=
  congr (coefficients_congr h (.eqRefl _)) (.eqRefl _)

private theorem add_read (F m A B d : PTm n) :
    Γ ⊢[PRAAx] image F m (added A B (succ d)) d ≐ reduce F m
      (GaussianRationalPolynomialBuffers.added (coefficients A (succ d)) (coefficients B (succ d)) (succ d)) d :=
  same_remainders (polynomial F m) _ _ m (succ d) (embedded_entries_to_codes _ _ _ (added_embedded_entries _ _ _))

private theorem mul_read (F m A B d e : PTm n) :
    Γ ⊢[PRAAx] image F m (product A B d e) (d+e) ≐ reduce F m
      (GaussianRationalPolynomialProduct.product (coefficients A (succ d)) (coefficients B (succ e)) d e) (d+e) :=
  same_remainders (polynomial F m) _ _ m (succ (d+e))
    (embedded_entries_to_codes _ _ _ (product_embedded_entries _ _ _ _))

theorem image_add {F m A B U V d : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] image F m A d ≐ image F m U d) (y : Γ ⊢[PRAAx] image F m B d ≐ image F m V d) :
    Γ ⊢[PRAAx] image F m (added A B (succ d)) d ≐ image F m (added U V (succ d)) d :=
  (add_read _ _ _ _ _).eqTrans ((plus hm (coefficients_length _ _) (coefficients_length _ _)
    (coefficients_length _ _) (coefficients_length _ _) x y).eqTrans (add_read _ _ _ _ _).eqSymm)

theorem image_mul {F m A B U V d e : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] image F m A d ≐ image F m U d) (y : Γ ⊢[PRAAx] image F m B e ≐ image F m V e) :
    Γ ⊢[PRAAx] image F m (product A B d e) (d+e) ≐ image F m (product U V d e) (d+e) :=
  (mul_read _ _ _ _ _ _).eqTrans ((multiply hm (coefficients_length _ _) (coefficients_length _ _)
    (coefficients_length _ _) (coefficients_length _ _) x y).eqTrans (mul_read _ _ _ _ _ _).eqSymm)

def line (F m A B d k i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift k) ⟶
  image (Syn.shift F) (Syn.shift m) (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift d) ≐
  image (Syn.shift F) (Syn.shift m) (cell (Syn.shift B) (Syn.shift i) (var 0)) (Syn.shift d))

def entries (F m A B d h k : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift h) ⟶
  line (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift B) (Syn.shift d) (Syn.shift k) (var 0))

ipra_subst line [Syn.subst_shift,Syn.shift_subst,subst_image,subst_cell]
ipra_subst entries [Syn.subst_shift,Syn.shift_subst,subst_line]

theorem read {F m A B d h k i j : PTm n} (e : Γ ⊢[PRAAx] entries F m A B d h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] image F m (cell A i j) d ≐ image F m (cell B i j) d := by
  ipra_specialize e at i as r with [hi] using [entries,subst_line]
  ipra_elim r at j with [hj] using [line,subst_image,subst_cell]

theorem rectangular_dots (F m P Q A B d h r s i j t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h r) (y : Γ ⊢[PRAAx] entries F m Q B d h s)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) (ht : Γ ⊢[PRAAx] le t h) :
    Γ ⊢[PRAAx] image F m (dot P Q d i j t) (d+d) ≐ image F m (dot A B d i j t) (d+d) := by
  ipra_induct_upto t using [subst_dot,subst_image]
  · exact image_congr ((dot_zero _ _ _ _ _).eqTrans (dot_zero _ _ _ _ _).eqSymm)
  · ipra_step [ih,hr] with [hm,x,y,hi,hj,ht] using [subst_entries,subst_dot,subst_image]
    have u := le_trans hr ht
    have b := image_mul hm (read x u hi) (read y u hj)
    exact (image_congr (dot_succ _ _ _ _ _ _)).eqTrans ((image_add hm ih b).eqTrans
      (image_congr (dot_succ _ _ _ _ _ _)).eqSymm)

theorem dots (F m P Q A B d h k i j t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h k) (y : Γ ⊢[PRAAx] entries F m Q B d h k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (ht : Γ ⊢[PRAAx] le t h) :
    Γ ⊢[PRAAx] image F m (dot P Q d i j t) (d+d) ≐ image F m (dot A B d i j t) (d+d) :=
  rectangular_dots _ _ _ _ _ _ _ _ _ _ _ _ _ hm x y hi hj ht

theorem cross_entry (F m P Q A B d h r s i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h r) (y : Γ ⊢[PRAAx] entries F m Q B d h s)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] image F m (cell (cross P Q d h r s) i j) (d+d) ≐
      image F m (cell (cross A B d h r s) i j) (d+d) :=
  (image_congr (cross_lookup _ _ _ _ _ _ _ _ hi hj)).eqTrans
    ((rectangular_dots _ _ _ _ _ _ _ _ _ _ _ _ _ hm x y hi hj (le_refl h)).eqTrans
      (image_congr (cross_lookup _ _ _ _ _ _ _ _ hi hj)).eqSymm)

theorem gram_entries (F m P Q A B d h k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h k) (y : Γ ⊢[PRAAx] entries F m Q B d h k) :
    Γ ⊢[PRAAx] matrix F m (embeddedTable (cross P Q d h k k) k (d+d))
      (embeddedTable (cross A B d h k k) k (d+d)) (d+d) k k := by
  unfold matrix row
  ipra_enter [hi,hj] with [hm,x,y] using [subst_reduce,subst_entries,subst_cross,subst_embeddedTable]
  exact (congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans
    ((cross_entry _ _ _ _ _ _ _ _ _ _ _ _ hm x y hi hj).eqTrans
      (congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqSymm)

#print axioms image_add
#print axioms image_mul
#print axioms rectangular_dots
#print axioms cross_entry
#print axioms gram_entries

end LeanProofs.IPRA.Analysis.RationalMonicResidues
