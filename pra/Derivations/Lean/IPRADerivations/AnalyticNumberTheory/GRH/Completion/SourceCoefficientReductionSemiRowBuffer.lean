import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn

/-!
# A row of a coefficient table as a coefficient buffer

A coefficient table stores the coefficient of degree `e` of its row `i` in the cell `(i, e)`. The
derivations of `SourceCoefficientReductionSemiDerivation` act on coefficient buffers of a horizon
`H`, which store the coefficient of degree `e` at the position `H - e`.

* `rowBuffer T i H` is the buffer of horizon `H` whose coefficient of degree `e ≤ H` is the cell
  `(i, e)` of the table `T` (`row_buffer_inside`); above the horizon its coefficients are zero
  (`row_buffer_outside`).
* `sameCoefficients C N C' N'` says that the buffer `C` of horizon `N` and the buffer `C'` of
  horizon `N'` have the same coefficient at every degree.
* `raising_sum_agreement`: two buffers with the same coefficients have the same image under a
  finite sum of derivations, at every degree.
* `derived_of_agreement`: so a finite sum of derivations that kills one of them kills the other.

The statements are for arbitrary terms in an arbitrary context.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open SourceCoefficientReductionSemiColumn (rowVanishes subst_rowVanishes vanishes_at)
open SourceCoefficientReductionSemiDerivation
  (raisingTerm raisingData subst_raisingData raisingBody raising_body_at raisingSum derivedRow subst_derivedRow
    derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (eulerCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The buffer of a table row -/

/-- The data of `rowBuffer`. -/
def rowData (T i H : PTm n) : PTm n := pairT T (pairT i H)

ipra_subst rowData [subst_pairT]

/-- The entry program of `rowBuffer`: the entry `j` is the cell `(i, H - j)`. -/
def rowBody : PTm 2 := cell (fstT (var 1)) (fstT (sndT (var 1))) (monus (sndT (sndT (var 1))) (var 0))

/-- The buffer of horizon `H` whose coefficient of degree `e ≤ H` is the cell `(i, e)` of `T`. -/
def rowBuffer (T i H : PTm n) : PTm n := sequence rowBody (succ H) (rowData T i H)

ipra_subst rowBuffer [subst_sequence, subst_rowData, ConciseIPRA.PTm.subst_succ]

theorem cell_congr (T i : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') : Γ ⊢[PRAAx] cell T i e ≐ cell T i e' := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl T, .eqRefl i, h] using [subst_cell]

theorem row_body_at (T i H j : PTm n) : Γ ⊢[PRAAx] inst2 rowBody j (rowData T i H) ≐ cell T i (monus H j) := by
  simp only [rowBody, rowData, inst2, subst_cell, subst_fstT, subst_sndT, PTm.subst_monus, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) T (pairT i H)
  ipra_congr (cell (var 0) (var 1) (monus (var 2) (var 3)) : PTm 4)
    with [fst_pair T (pairT i H), t1.fstE, t1.sndE, .eqRefl j] using [subst_cell, PTm.subst_monus]

/-- The coefficient of degree `e ≤ H` of the row buffer is the cell `(i, e)`. -/
theorem row_buffer_inside (T i H e : PTm n) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] exponentCoefficient (rowBuffer T i H) H e ≐ cell T i e := by
  have h := Order.lt_succ_of_le (Common.monus_le_self (Γ := Γ) H e)
  exact (exponent_inside _ _ _ he).eqTrans
    ((sequence_decode rowBody h (x := rowData T i H)).eqTrans
      ((row_body_at T i H _).eqTrans (cell_congr T i (Common.monus_monus_of_le he))))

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

ipra_subst sameCoefficients [subst_up_shift', subst_exponentCoefficient]

theorem same_coefficients_at (C N C' N' x : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N') :
    Γ ⊢[PRAAx] exponentCoefficient C N x ≐ exponentCoefficient C' N' x := by
  ipra_elim h at x using [sameCoefficients, subst_exponentCoefficient]

variable (cB lB dB : PTm 2)

private theorem agreement_term (C N C' N' b y d a : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N') :
    Γ ⊢[PRAAx] inst2 (raisingBody cB lB dB) a (raisingData C N b y d) ≐
      inst2 (raisingBody cB lB dB) a (raisingData C' N' b y d) := by
  have termEq : Γ ⊢[PRAAx] raisingTerm cB lB dB C N b y d a ≐ raisingTerm cB lB dB C' N' b y d a := by
    unfold raisingTerm eulerCoefficient
    exact qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (same_coefficients_at C N C' N' _ h))
  exact (raising_body_at cB lB dB C N b y d a).eqTrans
    (termEq.eqTrans (raising_body_at cB lB dB C' N' b y d a).eqSymm)

/-- Two buffers with the same coefficients have the same image under a finite sum of derivations,
at every degree. -/
theorem raising_sum_agreement (C N C' N' b y K d : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N') :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ raisingSum cB lB dB C' N' b y K d := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold termsEqual
  ipra_enter [ha] with [h] using [subst_sameCoefficients, subst_raisingData]
  exact agreement_term cB lB dB _ _ _ _ _ _ _ (var 0) h

/-- Every coefficient of a finite sum of derivations applied to a buffer that it kills is zero, at
every degree. -/
theorem killed_at (C N b y K d : PTm n) (h : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C N b y K) N) :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ qzero :=
  (derived_row_coefficient cB lB dB C N b y K d).eqSymm.eqTrans (vanishes_at _ N d h)

/-- A finite sum of derivations that kills a buffer kills every buffer with the same
coefficients. -/
theorem derived_of_agreement (C N C' N' b y K : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N')
    (hC : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C N b y K) N) :
    Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C' N' b y K) N' := by
  unfold rowVanishes
  ipra_enter [he] with [h, hC] using [subst_sameCoefficients, subst_rowVanishes, subst_derivedRow,
    ConciseIPRA.PTm.subst_succ]
  exact (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_sum_agreement cB lB dB _ _ _ _ _ _ _ (var 0) h).eqSymm.eqTrans
      (killed_at cB lB dB _ _ _ _ _ (var 0) hC))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer
