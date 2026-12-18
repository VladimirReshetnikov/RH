import IPRADerivations.Algebra.FiniteFields.Words.Expansion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowWords
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanion

/-! # Multiplication matrices in the polynomial basis

Rows encode images of the ordered basis 1, X, …, X^(d−1).
Multiplication by the class of X has companion form, including
in degree one where there are no prescribed shift rows. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.Annihilator (point subst_point point_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (entry subst_entry fromRows subst_fromRows fromRows_at fromRows_lt fromRows_entry
   row unit unit_lt unit_at companion shiftRow)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a i j : PTm n}

def scalarData (p d H a : PTm n) := pairT (pairT p d) (pairT H a)

def basisImage : PTm 2 :=
  let p := fstT (fstT (var 1))
  mul p (sndT (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (xw p (var 0))

def multiplicationMatrix (p d H a : PTm n) := fromRows basisImage p d d (scalarData p d H a)

def companionMatrix (p d H : PTm n) := multiplicationMatrix p d H (point p d H)

ipra_subst scalarData
ipra_subst multiplicationMatrix [subst_fromRows,subst_scalarData]
ipra_subst companionMatrix [subst_multiplicationMatrix,subst_point]

theorem basisImage_at (p d H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 basisImage i (scalarData p d H a) ≐ mul p d H a (xw p i) := by
  unfold scalarData
  ipra_eval [basisImage,subst_mul,subst_xw]

theorem matrix_lt (a : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] lt (multiplicationMatrix p d H a) (PackedRectangle.size p d d) :=
  fromRows_lt _ _ _ _ (pos h)

theorem matrix_entry (a : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d (multiplicationMatrix p d H a) i j ≐ coef p (mul p d H a (xw p i)) j :=
  (fromRows_entry _ _ (pos h) hi hj).eqTrans (coef_congr (.eqRefl _) (basisImage_at _ _ _ _ _) (.eqRefl _))

theorem matrix_row (a : PTm n) (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d d (multiplicationMatrix p d H a) i ≐ mul p d H a (xw p i) := by
  have e := basisImage_at (Γ := Γ) p d H a i
  exact (fromRows_at _ (pos h) hi (lt_congr e.eqSymm (.eqRefl _) (bound h _ _))).eqTrans e

theorem matrix_first (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] row p d d (multiplicationMatrix p d H a) zero ≐ a := by
  refine (matrix_row _ h h.andE₂.andE₁).eqTrans ?_
  ipra_rw [xw_zero_eq] using [subst_mul]
  exact right_one h ha

theorem matrix_one (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] multiplicationMatrix p d H one ≐ unit p d := by
  refine PackedRectangle.ext (pos h) (matrix_lt _ h) (unit_lt _ (pos h)) ?_
  unfold PackedRectangle.agree PackedRectangle.sameColumn
  ipra_enter [hj,hi] with [h] using [subst_entry,subst_multiplicationMatrix,PackedRectangle.subst_unit,subst_valid]
  refine (matrix_entry _ h hi hj).eqTrans ((coef_congr (.eqRefl _) (left_one h (monomial_lt h hi))
    (.eqRefl _)).eqTrans ((monomial_digit _ _ (base h)).eqTrans (Prf.eqTrans ?_ (unit_at (base h) hi hj).eqSymm)))
  exact Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm)

theorem companion_matrix (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] companion p d (companionMatrix p d H) := by
  unfold companion shiftRow
  ipra_enter [hi,hj] with [h] using [subst_entry,subst_companionMatrix,subst_valid]
  exact (matrix_entry _ h (le_of_lt hi) hj).eqTrans
    ((coef_congr (.eqRefl _) (point_monomial h hi) (.eqRefl _)).eqTrans (monomial_digit _ _ (base h)))

#print axioms matrix_first
#print axioms matrix_one
#print axioms companion_matrix

end LeanProofs.IPRA.Algebra.FiniteFields
