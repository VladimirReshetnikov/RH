import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixEquality

/-! Cancellation in the rational coordinate matrices of marked
isometries. Products are compared literally but the factors need
only agree after canonical recoding. This permits arbitrary input
denominators and does not assume uniqueness of matrix codes. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCancellation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianTranslatedNonconstant (recode subst_recode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadMatrixTrace (same subst_same pre chain flip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (A B N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐
      recode (cell (Syn.shift B) (Syn.shift i) (var 0)))

def equal (A B M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ row (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_recode,subst_cell]
ipra_subst equal [Syn.subst_shift,Syn.shift_subst,subst_row]

variable {A B F G X Y M N K : PTm n}

theorem at_entry (h : Γ ⊢[PRAAx] equal A B M N) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ recode (cell B i j) := by
  have r : Γ ⊢[PRAAx] row A B N i := by ipra_elim h at i with [hi] using [equal,subst_row]
  ipra_elim r at j with [hj] using [row,subst_recode,subst_cell]

theorem after (T L : PTm n) (h : Γ ⊢[PRAAx] equal A B M N) :
    Γ ⊢[PRAAx] same (rightMap A T M N L) (rightMap B T M N L) M L := by
  unfold same
  ipra_enter [hi] with [h] using [subst_equal,subst_rightMap]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,h] using [subst_equal,subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,h] using [subst_equal,subst_scalarData]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact (qmul_recode_left _ _).eqSymm.eqTrans
    ((qmul_congr (at_entry h hi hk) (.eqRefl _)).eqTrans (qmul_recode_left _ _))

theorem cancel (inv : Γ ⊢[PRAAx] identityCells (rightMap G F N M N) N)
    (h : Γ ⊢[PRAAx] same (rightMap F X M N K) (rightMap F Y M N K) M K) :
    Γ ⊢[PRAAx] equal X Y N K := by
  have r := pre G N h
  unfold equal
  ipra_enter [hi] with [r,inv] using [subst_rightMap,subst_same,subst_identityCells]
  unfold row
  ipra_enter [hj] with [hi,r,inv] using [subst_rightMap,subst_same,subst_identityCells]
  exact (left_inverse_map_at _ _ _ _ _ _ _ _ inv hi hj).eqSymm.eqTrans
    ((SpreadMatrixTrace.read r hi hj).eqTrans (left_inverse_map_at _ _ _ _ _ _ _ _ inv hi hj))

theorem mark (inv : Γ ⊢[PRAAx] identityCells (rightMap G F N M N) N)
    (pair : Γ ⊢[PRAAx] equal F B M N)
    (h : Γ ⊢[PRAAx] same (rightMap F X M N K) (rightMap B Y M N K) M K) :
    Γ ⊢[PRAAx] equal X Y N K :=
  cancel inv (chain h (flip (after Y K pair)))

#print axioms cancel
#print axioms mark

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCancellation
