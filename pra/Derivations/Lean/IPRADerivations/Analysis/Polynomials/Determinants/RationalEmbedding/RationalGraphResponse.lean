import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMeasuredSlices
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Core.SpecializeTactic

/-! # Recover a coefficient response from polynomial values

Specialize the pointwise identities to the interpolation grid. The
embedded coefficient buffers are canonical, so comparison recovers
rational equality for the original entries, including raw codes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_equal)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (rational_equal_of_embed)
open RationalMatrixAlgebra (matEq matEqRow subst_matMul subst_up_shift)
open RationalPolynomialGaussianEmbedding
  (coefficients coefficients_length coefficients_canonical coefficient_lookup subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_of_values (P Q d u : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ d))
    (eq : Γ ⊢[PRAAx] Fm.all (value (Syn.shift P) (Syn.shift d) (var 0) ≐
      value (Syn.shift Q) (Syn.shift d) (var 0))) :
    Γ ⊢[PRAAx] rationalEq (entry P u) (entry Q u) := by
  have grid : Γ ⊢[PRAAx] gridEqual (coefficients P (succ d)) (coefficients Q (succ d)) d := by
    unfold gridEqual
    ipra_enter [_hi] with [eq] using [subst_coefficients,subst_value,Syn.subst_subst]
    ipra_elim eq at (gridPoint (var 0)) using [subst_value,value,Syn.subst_subst,Syn.inst_succ,Syn.subst_id]
  have e := coefficient_equal _ _ _ _ (coefficients_length _ _) (coefficients_length _ _)
    (coefficients_canonical _ _) (coefficients_canonical _ _) grid (Common.le_of_lt_succ hu)
  exact rational_equal_of_embed _ _ ((coefficient_lookup P _ _ hu).eqSymm.eqTrans
    (e.eqTrans (coefficient_lookup Q _ _ hu)))

/-- Each output polynomial agrees with the constant right change at every argument. -/
def responseValues (A D B h m k d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
      Fm.all (value (cell (Syn.shift (Syn.shift (Syn.shift A))) (var 2) (var 1))
          (Syn.shift (Syn.shift (Syn.shift d))) (var 0) ≐
        value (cell (Syn.shift (Syn.shift (Syn.shift (changeTable D B h m k d)))) (var 2) (var 1))
          (Syn.shift (Syn.shift (Syn.shift d))) (var 0))))

ipra_subst responseValues [Syn.shift,Syn.subst_subst,subst_value,subst_cell,subst_changeTable]

theorem responseValues_at {A D B h m k d i j : PTm n}
    (eq : Γ ⊢[PRAAx] responseValues A D B h m k d)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] Fm.all (value (Syn.shift (cell A i j)) (Syn.shift d) (var 0) ≐
      value (Syn.shift (cell (changeTable D B h m k d) i j)) (Syn.shift d) (var 0)) := by
  ipra_specialize eq at i as row with [hi] using [responseValues,subst_value,subst_cell,subst_up_shift]
  ipra_specialize row at j as pair with [hj] using [subst_value,subst_cell,subst_up_shift]
  simpa only [Syn.shift,subst_cell] using pair

theorem response_of_values (A D B h m k d : PTm n)
    (eq : Γ ⊢[PRAAx] responseValues A D B h m k d) :
    Γ ⊢[PRAAx] response A D B h m k d := by
  unfold response matEq matEqRow
  ipra_enter [hu,hi,hj] with [eq] using [subst_responseValues,subst_slice,subst_matMul,
    subst_rationalEq,subst_cell]
  let u := (var 2 : PTm (n+3))
  let sh (x : PTm n) := Syn.shift (Syn.shift (Syn.shift x))
  refine rationalEq_trans (rationalEq_of_eq (slice_at (sh A) u hi hj)) ?_
  refine rationalEq_trans (coefficient_of_values _ _ _ _ hu ?_)
    (rationalEq_of_eq (changeTable_at (sh D) (sh B) (sh m) hi hj hu))
  exact responseValues_at eq hi hj

#print axioms coefficient_of_values
#print axioms response_of_values

end LeanProofs.IPRA.Analysis.RationalGraphColumns
