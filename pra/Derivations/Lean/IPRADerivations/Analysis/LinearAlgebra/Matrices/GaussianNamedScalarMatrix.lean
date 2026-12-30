import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedAxisOperator
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Core.OffsetOrder

/-! # A common scalar as a family of one-by-one matrices

The arithmetic program repeats a single name in each phase slot.
A reciprocal identity for two names verifies every inverse row.
The canonical reciprocal supplies such an identity from apartness. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedScalarMatrix

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry subst_sequence)
open GaussianConstantName (constantF)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData multiply_fast multiply_canonical)
open GaussianNameEquivalence (crossEquivalent subst_crossEquivalent cross_trans cross_symm
  cross_data_congr diagonal_to_cross point_at_later)
open GaussianNameRingLaws (oneF constant_one_cross)
open GaussianNamedAxisOperator (Op ready)
open GaussianNamedCoordinateProjection (selector selector_at)
open GaussianNamedFiniteSumFamily (sample_at term_at)
open GaussianNamedLeftInverse (inverse subst_inverse)
open GaussianNamedLinearForm (nameF data subst_data)
open GaussianNamedMatrixAction (matrix subst_matrix row column)
open GaussianNamedMatrixFamily (valid)
open GaussianNamedRectangle (flip flip_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalReciprocal (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def addr : PTm 2 := sndT (var 1)
def table (m x : PTm n) := sequence (var 1) m x
def operator (f g : PR 2) : Op := ⟨f,g,addr,addr⟩

ipra_subst table [subst_sequence]

theorem addr_at (i j x : PTm n) : Γ ⊢[PRAAx] inst2 addr j (pairT i x) ≐ x := by
  ipra_eval [addr]

theorem table_at (m x k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] entry (table m x) k ≐ x := by
  simpa only [table,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    (sequence_decode (var 1) (x := x) hk)

theorem regular (f : PR 2) (x : PTm n) (hx : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] matrix f addr one one x := by
  unfold matrix GaussianNamedFiniteProductFamily.regularRows
  ipra_enter [_hi,_hj] with [hx] using [subst_pointCN,subst_pairT,subst_inst2]
  ipra_rw [addr_at] using [subst_pointCN]
  exact hx

theorem sample (f g : PR 2) (x y i j p : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f g (flip addr) addr) p (data one (pairT j x) (pairT i y)) ≐
      ap2 (multiplyF g f) (exponent one p) (multiplyData g f y x) := by
  let t := GaussianNamedLinearForm.address f g (flip addr) addr
  let z := pairT (pairT j x) (pairT i y)
  have read : Γ ⊢[PRAAx] inst2 t zero z ≐ multiplyData g f y x := by
    refine (GaussianNamedLinearForm.address_at f g (flip addr) addr zero (pairT j x) (pairT i y)).eqTrans ?_
    ipra_congr (multiplyData g f (var 0) (var 1) : PTm 2)
      with [addr_at i zero y,(flip_at addr j zero x).eqTrans (addr_at zero j x)]
      using [subst_multiplyData]
  exact (sample_at (multiplyF g f) t p one z).eqTrans
    (GaussianRationalFiniteSum.sum_singleton _ _
      ((term_at (multiplyF g f) t zero (exponent one p) z).eqTrans
        (congrAp2 _ (.eqRefl _) read)) (multiply_canonical g f y x _))

theorem singleton (f g : PR 2) (x y i j : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f g (flip addr) addr) (multiplyF g f)
      (data one (pairT j x) (pairT i y)) (multiplyData g f y x) := by
  have prod := multiply_fast g f y x hy hx
  have col := column f addr one one x j (regular f x hx) hj
  have rwg := row g addr one one y i (regular g y hy) hi
  refine diagonal_to_cross _ _ _ _ (GaussianNamedLinearForm.regular _ _ _ _ _ _ _ col rwg) prod ?_
  ipra_enter with [prod] using [subst_data,subst_multiplyData,subst_pointCN,subst_pairT,one]
  ipra_scope p sh Δ shifting [x,y,i,j]
  exact distance_congr (sample f g x' y' i' j' p).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (point_at_later _ _ p (exponent one p) prod (le_add_right _ _))

theorem left_inverse (f g : PR 2) (x y : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF g f) oneF (multiplyData g f y x) x) :
    Γ ⊢[PRAAx] inverse f g addr addr one one x y := by
  unfold inverse GaussianNamedRowRecovery.recovers
  ipra_enter [hi,hj] with [hx,hy,h] using [subst_data,subst_pairT,subst_inst2,subst_pointCN,
    subst_crossEquivalent,subst_multiplyData,one]
  ipra_scope [i,j] sh Δ shifting [x,y]
  rw [selector_at]
  have eq := (Order.eq_zero_of_lt_one hi).eqTrans (Order.eq_zero_of_lt_one hj).eqSymm
  have unit : Δ ⊢[PRAAx] crossEquivalent constantF oneF (GaussianRationalFiberVandermonde.delta i j) x' :=
    cross_data_congr constantF oneF qone _ x' x' (delta_equal i j eq).eqSymm (.eqRefl _) (constant_one_cross x')
  exact cross_trans _ _ _ _ _ _ (singleton f g x' y' i j hx hy hi hj)
    (cross_trans _ _ _ _ _ _ h (cross_symm _ _ _ _ unit))

theorem family (f g : PR 2) (m x y : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF g f) oneF (multiplyData g f y x) x) :
    Γ ⊢[PRAAx] valid f g addr addr m one one (table m x) (table m y) := by
  ipra_enter [hk] with [hx,hy,h] using [subst_matrix,subst_inverse,subst_table,subst_entry,
    subst_pointCN,subst_crossEquivalent,subst_multiplyData,one]
  ipra_scope k sh Δ shifting [m,x,y]
  have ex := (table_at m' x' k hk).eqSymm
  have ey := (table_at m' y' k hk).eqSymm
  have hx' := NameTactics.pointCN_data_congr ex hx
  have hy' := NameTactics.pointCN_data_congr ey hy
  have mul : Δ ⊢[PRAAx] multiplyData g f y' x' ≐
      multiplyData g f (entry (table m' y') k) (entry (table m' x') k) := by
    ipra_congr (multiplyData g f (var 0) (var 1) : PTm 2) with [ey,ex] using [subst_multiplyData]
  have prod := cross_data_congr _ _ _ _ _ _ mul ex h
  exact .andI (regular _ _ hx') (.andI (regular _ _ hy') (left_inverse _ _ _ _ hx' hy' prod))

theorem of_apart (f : PR 2) (m h x : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (ha : Γ ⊢[PRAAx] GaussianNameReciprocal.apart f h x) :
    Γ ⊢[PRAAx] ready (operator f (GaussianNameReciprocal.nameF f)) m one
      (table m x) (table m (GaussianNameReciprocal.nameData h x)) :=
  family f _ m x _ hx (GaussianNameReciprocal.name_fast f h x hx ha)
    (GaussianNameReciprocal.product_one_left f h x hx ha)

#print axioms table_at
#print axioms regular
#print axioms sample
#print axioms singleton
#print axioms left_inverse
#print axioms family
#print axioms of_apart

end LeanProofs.IPRA.Analysis.GaussianNamedScalarMatrix
