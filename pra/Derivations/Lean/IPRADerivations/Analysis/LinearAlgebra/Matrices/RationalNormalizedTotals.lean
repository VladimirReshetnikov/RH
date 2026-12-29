import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalRowNormalization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalTables
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumTactics

/-! # Summing normalized count rows

For a count row of mass c, each supported row of G has value U/c.
The masses can differ. Summing H such count rows and multiplying by G
therefore gives H copies of U. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.NaturalGram (dot terms_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open private ones_at from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOnesSquare
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq subst_divide)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)
open RationalRowSampling (ones subst_ones)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f d : PTm 2} {G U H r K x i j : PTm n}

def naturalRowsColumn (f d : PTm 2) : PTm 2 :=
  inst2 f (fstT (var 1)) (inst2 d (var 0) (sndT (var 1)))

theorem naturalRowsColumn_at (f d : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (naturalRowsColumn f d) i (pairT j x) ≐ inst2 f j (inst2 d i x) := by
  ipra_eval! [naturalRowsColumn,subst_inst2]

theorem naturalRows_column (f d : PTm 2) (H x : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] naturalColumn (naturalRowsColumn f d) (naturalRows f d H r x) H j (pairT j x) := by
  unfold naturalColumn
  ipra_enter [hi] with [hj] using [subst_naturalRows,subst_cell,subst_natCode,subst_inst2,subst_pairT]
  exact (naturalRows_at f d _ hi hj).eqTrans (natCode_congr (naturalRowsColumn_at f d _ _ _).eqSymm)

theorem naturalRow_ones (H : PTm n) :
    Γ ⊢[PRAAx] naturalRow one (ones H) H zero zero := by
  unfold naturalRow
  ipra_enter [hi] using [subst_ones,subst_cell,subst_natCode,subst_inst2]
  rw [SumTactics.inst2_one]
  exact ones_at (i := zero) (le_refl one) hi

theorem ones_naturalRows_at (f d : PTm 2) (H x : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (matMul (ones H) (naturalRows f d H r x) one H r) zero j ≐
      natCode (ap2 (sumF (naturalRowsColumn f d)) H (pairT j x)) := by
  refine (matMul_natural_dot (M := one) (le_refl one) hj (naturalRow_ones H)
    (naturalRows_column f d H x hj)).eqTrans (natCode_congr ?_)
  unfold dot
  apply sum_congr_bounded
  ipra_enter [_hi]
  refine (terms_at _ _ _ _ _).eqTrans ?_
  rw [SumTactics.inst2_one]
  exact one_mul _

def normalizedOnRows (f d : PTm 2) (G U H r K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    let y := inst2 d (var 0) (Syn.shift x)
    let c := ap2 (sumF f) (Syn.shift r) y
    le one c ⋏ normalizedOnRow f (Syn.shift G) (Syn.shift U) (Syn.shift r) (Syn.shift K) y c)

ipra_subst normalizedOnRows [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_ap2,subst_normalizedOnRow]

theorem naturalRows_normalized_at (h : Γ ⊢[PRAAx] normalizedOnRows f d G U H r K x)
    (hi : Γ ⊢[PRAAx] lt i H) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (naturalRows f d H r x) G H r K) i j) (cell U zero j) := by
  have row : Γ ⊢[PRAAx] le one (ap2 (sumF f) r (inst2 d i x)) ⋏
      normalizedOnRow f G U r K (inst2 d i x) (ap2 (sumF f) r (inst2 d i x)) := by
    ipra_elim h at i with [hi] using [normalizedOnRows,subst_inst2,subst_ap2,subst_normalizedOnRow]
  ipra_obtain ⟨pos,values⟩ := row
  refine naturalRow_normalize hi hj (naturalRows_read f r (d := d) (x := x) hi (.eqRefl _))
    (.eqRefl _) pos ?_
  ipra_elim values at j with [hj] using [normalizedOnRow,subst_rationalOnRow,subst_divide,
    subst_cell,subst_natCode]

theorem naturalRows_normalized_total (h : Γ ⊢[PRAAx] normalizedOnRows f d G U H r K x) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (ones H) (naturalRows f d H r x) one H r) G one r K)
      (scaleMat (natCode H) U one K) one K := by
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_normalizedOnRows,subst_rationalEq,subst_cell,
    subst_matMul,subst_ones,subst_naturalRows,subst_scaleMat,subst_natCode]
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_rationalEq,subst_cell]
  refine rationalEq_of_eq (Prf.eqTrans ?_ (scaleMat_at _ _ one _ zero _ (le_refl one) hj).eqSymm)
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  refine naturalRow_rational (le_refl one) hj (naturalRow_ones _) (sum_one_body _ zero) ?_
  unfold rationalOnRow
  ipra_enter [ha,_on] with [h,hj] using [subst_normalizedOnRows,subst_rationalEq,subst_cell,
    subst_matMul,subst_naturalRows,subst_inst2]
  exact naturalRows_normalized_at h ha hj

#print axioms naturalRowsColumn_at
#print axioms naturalRows_column
#print axioms naturalRow_ones
#print axioms ones_naturalRows_at
#print axioms naturalRows_normalized_at
#print axioms naturalRows_normalized_total

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
