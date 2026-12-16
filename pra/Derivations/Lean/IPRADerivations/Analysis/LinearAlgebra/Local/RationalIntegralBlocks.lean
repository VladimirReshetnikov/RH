import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Core.LogicTactics

/-! # Assemble integral rectangular blocks

All entries have decoded denominator one. For a square matrix this
is definitionally the predicate used by the integer determinant bound. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalBlockMatrices (hcatMat subst_hcatMat hcatMat_left hcatMat_right
  vcatMat subst_vcatMat vcatMat_top vcatMat_bot)
open RationalBorderScale (border subst_border)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow subst_integerRow)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixAlgebra (identityMat identityMat_diag identityMat_off)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B m p q i j : PTm n}

def integerRect (A m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ integerRow (Syn.shift A) (Syn.shift k) (var 0))

ipra_subst integerRect [Syn.subst_shift,Syn.shift_subst]

theorem integer_at (h : Γ ⊢[PRAAx] integerRect A m p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] denominatorOf (cell A i j) ≐ one := by
  have row : Γ ⊢[PRAAx] integerRow A p i := by
    ipra_elim h at i with [hi] using [integerRect,subst_integerRow]
  ipra_elim row at j with [hj] using [integerRow,subst_cell,subst_denominatorOf]

private theorem den_congr {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] denominatorOf y ≐ one) : Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  ipra_rw [e] using [subst_denominatorOf]
  exact h

private theorem hcat_at (ha : Γ ⊢[PRAAx] integerRect A m p) (hb : Γ ⊢[PRAAx] integerRect B m q)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (p+q)) :
    Γ ⊢[PRAAx] denominatorOf (cell (hcatMat A B m p q) i j) ≐ one := by
  ipra_rcases lt_or_le j p as left | right with [ha,hb,hi,hj]
  · exact den_congr (hcatMat_left _ _ _ _ _ _ _ hi left) (integer_at ha hi left)
  have k := eq_add_of_le right
  exact den_congr (hcatMat_right _ _ _ _ _ _ _ hi right hj) (integer_at hb hi (by ipra_le! with [k,hj]))

theorem integer_hcat (ha : Γ ⊢[PRAAx] integerRect A m p) (hb : Γ ⊢[PRAAx] integerRect B m q) :
    Γ ⊢[PRAAx] integerRect (hcatMat A B m p q) m (p+q) := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [ha,hb] using [subst_integerRect,subst_cell,subst_denominatorOf,subst_hcatMat]
  exact hcat_at ha hb hi hj

private theorem vcat_at (ha : Γ ⊢[PRAAx] integerRect A p m) (hb : Γ ⊢[PRAAx] integerRect B q m)
    (hi : Γ ⊢[PRAAx] lt i (p+q)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] denominatorOf (cell (vcatMat A B p q m) i j) ≐ one := by
  ipra_rcases lt_or_le i p as top | bot with [ha,hb,hi,hj]
  · exact den_congr (vcatMat_top _ _ _ _ _ _ _ top hj) (integer_at ha top hj)
  have k := eq_add_of_le bot
  exact den_congr (vcatMat_bot _ _ _ _ _ _ _ bot hi hj) (integer_at hb (by ipra_le! with [k,hi]) hj)

theorem integer_vcat (ha : Γ ⊢[PRAAx] integerRect A p m) (hb : Γ ⊢[PRAAx] integerRect B q m) :
    Γ ⊢[PRAAx] integerRect (vcatMat A B p q m) (p+q) m := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [ha,hb] using [subst_integerRect,subst_cell,subst_denominatorOf,subst_vcatMat]
  exact vcat_at ha hb hi hj

theorem integer_stack (U P p q : PTm n) (hu : Γ ⊢[PRAAx] integerRect U p (p+q))
    (hp : Γ ⊢[PRAAx] integerRect P q (p+q)) :
    Γ ⊢[PRAAx] integerMatrix (vcatMat U P p q (p+q)) (p+q) :=
  integer_vcat hu hp

private theorem border_at (M : PTm n) (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] denominatorOf (cell (border M q) i j) ≐ one := by
  refine den_congr (scaleMat_at (natCode M) (identityMat q) q q i j hi hj) ?_
  ipra_rcases eq_or_ne i j as diag | off with [hi,hj]
  · exact den_congr ((RationalAlgebra.multiply_congr (.eqRefl _) (identityMat_diag q i j hi hj diag)).eqTrans
      (natCode_multiply M one)) (normalize_unit_denominator _)
  exact den_congr ((RationalAlgebra.multiply_congr (.eqRefl _) (identityMat_off q i j hi hj off)).eqTrans
    (natCode_multiply M zero)) (normalize_unit_denominator _)

theorem integer_border (M q : PTm n) : Γ ⊢[PRAAx] integerMatrix (border M q) q := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_denominatorOf,subst_border]
  exact border_at _ hi hj

#print axioms integer_hcat
#print axioms integer_stack
#print axioms integer_border

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
