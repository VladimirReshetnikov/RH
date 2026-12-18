import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsRunning
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum

/-! Add a coded list of factor prices exactly, with independent
numerator, denominator and signed price tables. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalLogarithmRate (under_product_sum)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalRateCeiling (under)
open private reader from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsFinite

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_of_factors (r : ZB) (U V y D m : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] under (capProduct U m) (capProduct V m) D (r.sum m y) := by
  apply under_product_sum reader reader r U V y m D hd
  simpa only [reader,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,
    factorPrices] using hr

variable {Δ : List (Fm PTm 1)}

theorem log_of_factor_prices (r : ZB) (S U V y m k D : PTm 1)
    (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] nonzeroEntries S m)
    (caps : Δ ⊢[PRAAx] factorCaps S U V m) (hr : Δ ⊢[PRAAx] factorPrices r U V y D m) :
    Δ ⊢[PRAAx] logBound (determinant (diagonal S m) m) k D (ZT.ofNat k*r.sum m y) :=
  log_of_diagonal _ _ _ _ _ _ _ hd hs caps (under_of_factors _ _ _ _ _ _ hd hr)

#print axioms under_of_factors
#print axioms log_of_factor_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
