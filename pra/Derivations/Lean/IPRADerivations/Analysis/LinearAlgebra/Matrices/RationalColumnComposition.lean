import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Foundations.BoundedSyntax

/-! Only the image of the scalar unit has to be cleared. A basis for
the whole power algebra is unnecessary, for example when the selected
element generates a proper subalgebra. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.Analysis.RationalColumnComposition

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalSquareComposition (same mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equal (A B m j k : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift A) (var 0) (Syn.shift j) ≐ cell (Syn.shift B) (var 0) (Syn.shift k))
def first (A B m : PTm n) := equal A B m zero zero
ipra_subst equal [Syn.subst_shift,Syn.shift_subst]
ipra_subst first

def schema (A B m : PTm n) : BFm n := .all m
  (.eq (cell (Syn.shift A) (var 0) (Syn.shift (zero : PTm n))) (cell (Syn.shift B) (var 0) (Syn.shift (zero : PTm n))))

theorem schema_eq (A B m : PTm n) : formula (schema A B m) = first A B m := rfl

theorem get {A B m j k i : PTm n} (h : Γ ⊢[PRAAx] equal A B m j k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i k := by
  ipra_elim h at i with [hi] using [equal]

theorem at_first {A B m i : PTm n} (h : Γ ⊢[PRAAx] first A B m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell A i zero ≐ cell B i zero := get h hi

theorem restrict {A B m : PTm n} (h : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] first A B m := by
  unfold first equal
  ipra_enter [hi] with [h]
  exact RationalSquareComposition.get h hi (le_trans (Common.one_le_succ _) hi)

theorem join {A B C m : PTm n} (h : Γ ⊢[PRAAx] first A B m) (k : Γ ⊢[PRAAx] first B C m) :
    Γ ⊢[PRAAx] first A C m := by
  unfold first equal
  ipra_enter [hi] with [h,k]
  exact (at_first h hi).eqTrans (at_first k hi)

theorem compose_at (T : PTm n) {A B m j k i : PTm n} (h : Γ ⊢[PRAAx] equal A B m j k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (mul T A m) i j ≐ cell (mul T B m) i k := by
  refine (right_map_cell T A m m m i j hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell T B m m m i k hi hk).eqSymm)
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hr] with [h]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (get h hr)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem compose (T : PTm n) {A B m : PTm n} (h : Γ ⊢[PRAAx] first A B m) :
    Γ ⊢[PRAAx] first (mul T A m) (mul T B m) m := by
  unfold first equal
  ipra_enter [hi] with [h]
  have hm := le_trans (Common.one_le_succ _) hi
  exact compose_at _ h hi hm hm

#print axioms compose

end LeanProofs.IPRA.Analysis.RationalColumnComposition
