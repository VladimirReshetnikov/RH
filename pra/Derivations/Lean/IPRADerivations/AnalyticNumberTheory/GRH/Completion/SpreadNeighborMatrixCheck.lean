import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborShellCheck

/-! Computed costs for the three matrix tests in the finite
integral isometry search. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMatrixCheck

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianTranslatedNonconstant (recode subst_recode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadNeighborIntegral (integer integral subst_integral subst_integer)
open SpreadNeighborShellCheck (miss subst_miss matched integerTest subst_integerTest)
open SpreadNeighborResidueMatrix (entry)
open SpreadMatrixTrace (same subst_same read)
open SpreadInducedAction (identity_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (A : PTm 2) : PTm 2 :=
  ap2 (sumF A) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def cost (A : PTm 2) (N x : PTm n) := ap2 (sumF (row A)) N (pairT N x)

def ints : PTm 2 := integerTest (cell (sndT (var 1)) (fstT (var 1)) (var 0))
def unit : PTm 2 :=
  miss (recode (cell (sndT (var 1)) (fstT (var 1)) (var 0))) (delta (fstT (var 1)) (var 0))
def compare : PTm 2 :=
  miss (cell (fstT (sndT (var 1))) (fstT (var 1)) (var 0))
    (cell (sndT (sndT (var 1))) (fstT (var 1)) (var 0))

ipra_subst cost

theorem row_at (A : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (row A) i (pairT N x) ≐ ap2 (sumF A) N (pairT i x) := by
  ipra_eval [row]

theorem ints_at (X i j : PTm n) :
    Γ ⊢[PRAAx] inst2 ints j (pairT i X) ≐ integerTest (cell X i j) := by
  ipra_eval [ints,subst_integerTest,subst_cell]

theorem unit_at (X i j : PTm n) :
    Γ ⊢[PRAAx] inst2 unit j (pairT i X) ≐ miss (recode (cell X i j)) (delta i j) := by
  ipra_eval [unit,subst_miss,subst_cell,subst_delta,subst_recode]

theorem compare_at (X Y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 compare j (pairT i (pairT X Y)) ≐ miss (cell X i j) (cell Y i j) := by
  ipra_eval [compare,subst_miss,subst_cell]

variable {N X Y i j x : PTm n} {A : PTm 2}

theorem at_cell (h : Γ ⊢[PRAAx] cost A N x ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 A j (pairT i x) ≐ zero :=
  sum_zero_elim A ((row_at _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ h hi)) hj

theorem vanishes (A : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ap2 (sumF A) (Syn.shift N) (pairT (var 0) (Syn.shift x)) ≐ zero)) :
    Γ ⊢[PRAAx] cost A N x ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hi]
  exact (row_at _ _ _ _).eqTrans (h.allOpen.wk.impE hi)

theorem integer_of_zero (h : Γ ⊢[PRAAx] cost ints N X ≐ zero) :
    Γ ⊢[PRAAx] integral X N := by
  ipra_enter [hi,hj] with [h] using [subst_cost,subst_integer,subst_cell]
  exact Common.eq_of_eqb_compl_zero ((ints_at _ _ _).eqSymm.eqTrans (at_cell h hi hj))

theorem zero_of_integer (h : Γ ⊢[PRAAx] integral X N) :
    Γ ⊢[PRAAx] cost ints N X ≐ zero := by
  apply vanishes
  ipra_enter [hi] with [h] using [subst_integral]
  apply sum_zero_of_bounded
  ipra_enter [hj] with [h,hi] using [subst_integral]
  exact (ints_at _ _ _).eqTrans (matched (entry h hi hj))

theorem identity_of_zero (h : Γ ⊢[PRAAx] cost unit N X ≐ zero) :
    Γ ⊢[PRAAx] identityCells X N := by
  ipra_enter [hi,hj] with [h] using [subst_cost,subst_delta,subst_recode,subst_cell]
  exact Common.eq_of_eqb_compl_zero ((unit_at _ _ _).eqSymm.eqTrans (at_cell h hi hj))

theorem zero_of_identity (h : Γ ⊢[PRAAx] identityCells X N) :
    Γ ⊢[PRAAx] cost unit N X ≐ zero := by
  apply vanishes
  ipra_enter [hi] with [h] using [subst_identityCells]
  apply sum_zero_of_bounded
  ipra_enter [hj] with [h,hi] using [subst_identityCells]
  exact (unit_at _ _ _).eqTrans (matched (identity_at _ _ _ _ h hi hj))

theorem same_of_zero (h : Γ ⊢[PRAAx] cost compare N (pairT X Y) ≐ zero) :
    Γ ⊢[PRAAx] same X Y N N := by
  ipra_enter [hi,hj] with [h] using [subst_cost,subst_cell]
  exact Common.eq_of_eqb_compl_zero ((compare_at _ _ _ _).eqSymm.eqTrans (at_cell h hi hj))

theorem zero_of_same (h : Γ ⊢[PRAAx] same X Y N N) :
    Γ ⊢[PRAAx] cost compare N (pairT X Y) ≐ zero := by
  apply vanishes
  ipra_enter [hi] with [h] using [subst_same]
  apply sum_zero_of_bounded
  ipra_enter [hj] with [h,hi] using [subst_same]
  exact (compare_at _ _ _ _).eqTrans (matched (read h hi hj))

#print axioms integer_of_zero
#print axioms zero_of_integer
#print axioms identity_of_zero
#print axioms zero_of_identity
#print axioms same_of_zero
#print axioms zero_of_same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMatrixCheck
