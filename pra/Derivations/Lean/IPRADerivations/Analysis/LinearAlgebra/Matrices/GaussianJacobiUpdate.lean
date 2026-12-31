import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiColumns

/-! # From the entry calculation to a full Gram block -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column subst_column)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (negative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U m k N i j r x c s : PTm n}

def columns (T U N i j c s : PTm n) :=
  blockEq c s (column T N i) (column T N j) (cross T N i j)
    (column U N i) (column U N j) (cross U N i j)

ipra_subst columns [subst_blockEq,subst_column,subst_cross]

theorem block_transport {a b p A B P x y z X Y Z : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ x) (hb : Γ ⊢[PRAAx] b ≐ y) (hp : Γ ⊢[PRAAx] p ≐ z)
    (hA : Γ ⊢[PRAAx] A ≐ X) (hB : Γ ⊢[PRAAx] B ≐ Y) (hP : Γ ⊢[PRAAx] P ≐ Z)
    (h : Γ ⊢[PRAAx] blockEq c s x y z X Y Z) :
    Γ ⊢[PRAAx] blockEq c s a b p A B P := by
  ipra_rw [ha,hb,hp,hA,hB,hP] using [subst_blockEq]
  exact h

theorem realPair_congr {u v U V : PTm n} (e : Γ ⊢[PRAAx] u ≐ U) (f : Γ ⊢[PRAAx] v ≐ V) :
    Γ ⊢[PRAAx] realPair u v ≐ realPair U V :=
  add_congr (multiply_congr (congrFst e) (congrFst f)) (multiply_congr (congrSnd e) (congrSnd f))

theorem columns_zero (T U i j c s : PTm n) :
    Γ ⊢[PRAAx] columns T U zero i j c s :=
  block_transport (column_zero T i) (column_zero T j) (cross_zero T i j)
    (column_zero U i) (column_zero U j) (cross_zero U i j) (block_zero c s)

theorem columns_succ (h : Γ ⊢[PRAAx] columns T U r i j c s)
    (e : Γ ⊢[PRAAx] cell U r i ≐ mix c s (cell T r i) (cell T r j))
    (f : Γ ⊢[PRAAx] cell U r j ≐ mix (negative s) c (cell T r i) (cell T r j)) :
    Γ ⊢[PRAAx] columns T U (succ r) i j c s :=
  block_transport (column_succ T r i) (column_succ T r j) (cross_succ T r i j)
    ((column_succ U r i).eqTrans (add_congr (.eqRefl _) (qnormSq_congr e)))
    ((column_succ U r j).eqTrans (add_congr (.eqRefl _) (qnormSq_congr f)))
    ((cross_succ U r i j).eqTrans (add_congr (.eqRefl _) (realPair_congr e f)))
    (block_add h (block_entry c s (cell T r i) (cell T r j)))

theorem turn_prefix (T c s : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (bound : Γ ⊢[PRAAx] le N m) :
    Γ ⊢[PRAAx] columns T (turn T m k i j c s) N i j c s := by
  ipra_induct_upto N (⟨trivial,trivial,trivial⟩) using [subst_columns]
  · exact columns_zero _ _ _ _ _ _
  · ipra_step [ih,hr] with [hi,hj,hne,bound] using [subst_columns,subst_turn]
    have h := lt_of_lt_of_le hr bound
    exact columns_succ ih (turn_first _ _ _ _ h hi) (turn_second _ _ _ h hj hne)

theorem turn_columns (T m c s : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] columns T (turn T m k i j c s) m i j c s :=
  turn_prefix T c s hi hj hne (le_refl m)

#print axioms subst_columns
#print axioms block_transport
#print axioms realPair_congr
#print axioms columns_zero
#print axioms columns_succ
#print axioms turn_prefix
#print axioms turn_columns

end LeanProofs.IPRA.Analysis.GaussianJacobi
