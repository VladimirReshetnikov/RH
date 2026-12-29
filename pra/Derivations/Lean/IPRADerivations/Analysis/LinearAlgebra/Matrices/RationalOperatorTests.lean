import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorColumnsTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorPlateau

/-! # Extending a finite family of trace equalities

At the computed plateau, agreement of two trace functionals on
the first N family members extends through the next block. No
assumption about later blocks is required. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalOperatorColumns

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm recode_eq_of_rationalEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_well_formed)
open RationalNormalForm (normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {X Y m N x k : PTm n}

def traceAgreement (F : PTm 2) (X Y m N x : PTm n) :=
  let d := Syn.shift m
  let A := inst2 F (var 0) (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matTrace (matMul (Syn.shift X) A d d d) d ≐ matTrace (matMul (Syn.shift Y) A d d d) d)

ipra_subst traceAgreement [Syn.shift_subst,Syn.subst_shift,subst_matTrace,subst_matMul,subst_inst2]

theorem traceAgreement_at (h : Γ ⊢[PRAAx] traceAgreement F X Y m N x) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] matTrace (matMul X (inst2 F k x) m m m) m ≐
      matTrace (matMul Y (inst2 F k x) m m m) m := by
  ipra_elim h at k with [hk] using [traceAgreement,subst_matTrace,subst_matMul,subst_inst2]

theorem agreement_rows (h : Γ ⊢[PRAAx] traceAgreement F X Y m N x) :
    Γ ⊢[PRAAx] matEq (matMul (traceRow X m) (pack F m N x) one (m*m) N)
      (matMul (traceRow Y m) (pack F m N x) one (m*m) N) one N := by
  unfold matEq matEqRow
  ipra_enter [hi,hk] with [h] using [subst_rationalEq,subst_cell,subst_matMul,subst_traceRow,
    subst_pack,subst_traceAgreement,PTm.subst_mul]
  apply rationalEq_of_eq
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_cell]
  exact (trace_exact _ _ _ _ hk).eqTrans ((traceAgreement_at h hk).eqTrans
    (trace_exact _ _ _ _ hk).eqSymm)

theorem agreement_of_rows
    (h : Γ ⊢[PRAAx] matEq (matMul (traceRow X m) (pack F m N x) one (m*m) N)
      (matMul (traceRow Y m) (pack F m N x) one (m*m) N) one N) :
    Γ ⊢[PRAAx] traceAgreement F X Y m N x := by
  dsimp only [traceAgreement]
  ipra_enter [hk] with [h] using [subst_matTrace,subst_inst2,subst_matEq,subst_matMul,subst_traceRow,
    subst_pack,PTm.subst_mul]
  have a := matEq_at h (i := zero) (le_refl one) hk
  have e := rationalEq_trans (rationalEq_symm (trace_at _ _ _ _ hk))
    (rationalEq_trans a (trace_at _ _ _ _ hk))
  exact (normalize_fixed_point _ (matTrace_well_formed _ _)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq e).eqTrans (normalize_fixed_point _ (matTrace_well_formed _ _)))

theorem extend_tests (b : PTm n) (h : Γ ⊢[PRAAx] traceAgreement F X Y m (plateau F m b x) x) :
    Γ ⊢[PRAAx] traceAgreement F X Y m (plateau F m b x+b) x :=
  agreement_of_rows (agree_of_span (plateau_fixes F m b x) (agreement_rows h))

#print axioms traceAgreement_at
#print axioms agreement_rows
#print axioms agreement_of_rows
#print axioms extend_tests

end LeanProofs.IPRA.Analysis.RationalOperatorColumns
