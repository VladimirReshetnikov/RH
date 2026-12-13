import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentReal
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianMonicReductionIntegral
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! The monic polynomial with all grid nodes as roots has Gaussian integer coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalIntegralRows (integral integralRows integral_congr integral_zero integral_one
  integral_mul integral_sub integral_rows_intro integral_row_at integral_rows_congr subst_integral
  subst_integralRows)
open GaussianRationalLinearProduct (delayed subst_delayed delayed_zero delayed_succ linear
  subst_linear linear_length linear_lookup)
open GaussianRationalIntegralPolynomialBuffers (padded_integral singleton_integral)
open GaussianRationalReconstruction (reconstruct subst_reconstruct reconstruct_zero reconstruct_succ
  reconstruct_monic reconstruct_length)
open GaussianRationalFiniteGridIdentity (grid grid_lookup subst_grid gridPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem delayed_integral (A i : PTm n) (h : Γ ⊢[PRAAx] integralRows A) :
    Γ ⊢[PRAAx] integral (delayed A (length A) i) := by
  ipra_cases (zero_or_succ i) as [hz,hs] with [h]
  · ipra_rw [hz] using [subst_integral,subst_delayed]
    exact integral_congr (delayed_zero _ _).eqSymm integral_zero
  · ipra_rw [hs] using [subst_integral,subst_delayed]
    exact integral_congr (delayed_succ _ _ _).eqSymm (padded_integral _ _ _ (.eqRefl _) h)

theorem linear_integral (A z : PTm n) (h : Γ ⊢[PRAAx] integralRows A)
    (hz : Γ ⊢[PRAAx] integral z) :
    Γ ⊢[PRAAx] integralRows (linear A z (length A)) := by
  apply integral_rows_intro
  ipra_enter [hi] with [h,hz] using
    [subst_integralRows,subst_integral,subst_entry,subst_length,subst_linear]
  have e := Order.le_of_lt_succ (lt_congr (.eqRefl _) (linear_length _ _ _) hi)
  exact integral_congr (linear_lookup _ _ _ _ e).eqSymm
    (integral_sub (padded_integral _ _ _ (.eqRefl _) h) (integral_mul (delayed_integral _ _ h) hz))

theorem grid_polynomial_integral (U k : PTm n) :
    Γ ⊢[PRAAx] integralRows (reconstruct (grid U) (succ U) k) := by
  ipra_induct k using [subst_integralRows,subst_reconstruct,subst_grid]
  · exact integral_rows_congr (reconstruct_zero _ _).eqSymm (singleton_integral _ integral_one)
  · ipra_step [ih] using [subst_integralRows,subst_reconstruct,subst_grid]
    ipra_scope i sh Δ
    refine integral_rows_congr (reconstruct_succ _ _ _).eqSymm (linear_integral _ _ ih ?_)
    refine integral_congr (grid_lookup _ _ ?_).eqSymm (real_point _).andE₁
    exact Order.lt_succ_of_le (le_congr (succ_monus_succ (sh U) i).eqSymm (.eqRefl _)
      (Common.monus_le_self (sh U) i))

#print axioms delayed_integral
#print axioms linear_integral
#print axioms grid_polynomial_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
