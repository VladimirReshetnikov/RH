import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeBilinear

/-! The sparse substitution and its transpose give exactly the same
Gaussian bilinear form, on arbitrary assignments of both variable families. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiply_body_at multiplyBody)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairingBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  qmul (entry (sndT b) (var 0)) (linearForm (fstT a) (fstT b) (sndT a) (var 0))

def linearPairing (M m N x y : PTm n) :=
  sum pairingBody N (bilinearData M m x y)
ipra_subst linearPairing [subst_sum,subst_bilinearData]

theorem pairing_body_at (M m x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairingBody i (bilinearData M m x y) ≐
      qmul (entry y i) (linearForm M x m i) := by
  ipra_eval [pairingBody,bilinearData,subst_entry,subst_linearForm,subst_qmul]

theorem linear_pairing_transpose (M m N U x y : PTm n) (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] linearPairing M m N x y ≐
      linearPairing (sparseTranspose M m N U) N U y x := by
  refine Prf.eqTrans ?_ ((GaussianRationalFubini.fubini bilinearGrid N U
    (bilinearData M m x y)).eqTrans ?_)
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_bilinearData]
    rw [← GaussianRationalFubini.row_sum_body_at]
    exact (pairing_body_at _ _ _ _ _).eqTrans
      ((bilinear_row _ _ _ _ _ _ (h.allOpen.wk.impE hi)).eqSymm.eqTrans
        (row_sum_at _ _ _ _).eqSymm)
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hu] using [subst_pairT,subst_bilinearData,subst_sparseTranspose]
    rw [← GaussianRationalFubini.column_sum_body_at]
    exact (column_sum_at _ _ _ _).eqTrans
      ((bilinear_column _ _ _ _ _ _ _ hu).eqTrans (pairing_body_at _ _ _ _ _).eqSymm)

#print axioms pairing_body_at
#print axioms linear_pairing_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
