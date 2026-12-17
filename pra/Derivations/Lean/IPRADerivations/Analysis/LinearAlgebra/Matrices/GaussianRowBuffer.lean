import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.Core.EvalTactics

/-! # Store a matrix row as a polynomial buffer

The columns are indexed by increasing degree. Horner evaluation reads
the highest coefficient first, so reverse the row over its full width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient
  exponent_inside exponent_outside)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The data of `rowBuffer`. -/
def rowData (T i H : PTm n) : PTm n := pairT T (pairT i H)

ipra_subst rowData

/-- The entry program of `rowBuffer`: the entry `j` is the cell `(i, H - j)`. -/
def rowBody : PTm 2 := cell (fstT (var 1)) (fstT (sndT (var 1))) (monus (sndT (sndT (var 1))) (var 0))

/-- The buffer of horizon `H` whose coefficient of degree `e ≤ H` is the cell `(i, e)` of `T`. -/
def rowBuffer (T i H : PTm n) : PTm n := sequence rowBody (succ H) (rowData T i H)

ipra_subst rowBuffer

theorem cell_congr (T i : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') : Γ ⊢[PRAAx] cell T i e ≐ cell T i e' := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl T, .eqRefl i, h]

theorem row_body_at (T i H j : PTm n) : Γ ⊢[PRAAx] inst2 rowBody j (rowData T i H) ≐ cell T i (monus H j) := by
  ipra_eval [rowBody,rowData,subst_cell,PTm.subst_monus]

theorem row_buffer_length (T i H : PTm n) :
    Γ ⊢[PRAAx] length (rowBuffer T i H) ≐ succ H := sequence_length _ _ _

theorem row_buffer_at (T i H e : PTm n) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] entry (rowBuffer T i H) (monus H e) ≐ cell T i e :=
  (sequence_decode rowBody (Order.lt_succ_of_le (Common.monus_le_self H e)) (x := rowData T i H)).eqTrans
    ((row_body_at T i H _).eqTrans (cell_congr T i (Common.monus_monus_of_le he)))

/-- The coefficient of degree `e ≤ H` of the row buffer is the cell `(i, e)`. -/
theorem row_buffer_inside (T i H e : PTm n) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer T i H) H e ≐ cell T i e :=
  (exponent_inside _ _ _ he).eqTrans (row_buffer_at T i H e he)

/-- Above the horizon the row buffer has no coefficient. -/
theorem row_buffer_outside (T i H e : PTm n) (he : Γ ⊢[PRAAx] lt H e) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer T i H) H e ≐ qzero :=
  exponent_outside _ _ _ he

/-! ## Buffers with the same coefficients -/

/-- The buffer `C` of horizon `N` and the buffer `C'` of horizon `N'` have the same coefficient at
every degree. -/
def sameCoefficients (C N C' N' : PTm n) : Fm PTm n :=
  .all (exponentCoefficient (Syn.shift C) (Syn.shift N) (var 0) ≐
    exponentCoefficient (Syn.shift C') (Syn.shift N') (var 0))

ipra_subst sameCoefficients [subst_up_shift']

theorem same_coefficients_at (C N C' N' x : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N') :
    Γ ⊢[PRAAx] exponentCoefficient C N x ≐ exponentCoefficient C' N' x := by
  ipra_elim h at x using [sameCoefficients]

#print axioms row_buffer_at
#print axioms same_coefficients_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer
