import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftLocal
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalEulerDivisibility

/-! Group together the contributions at each fixed source degree
before testing divisibility. This preserves cancellation across sites. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalPolynomialProductGaussianEmbedding (contribution subst_contribution contribution_body_at)
open RationalPolynomialPowers (power subst_power)
open RationalFiniteFubini (rowFirst columnFirst column subst_column row_sum_at)
open GaussianRationalFubini (row_body_at column_body_at row_entry column_entry)

export RationalPrimeDivisibility (natural_multiple_value clears subst_clears clears_iff clears_sum clears_product
  clears_zero clears_congr nonzero_code)
export RationalEulerProduct (mixed_power_clears)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeCell (p e N X Y k i d : PTm n) :=
  contribution (power (entry X i) N (pw p e)) (entry Y i) N k d
ipra_subst degreeCell

def degreeMatrix : PTm 3 :=
  let t := fstT (var 2)
  let a := sndT t
  degreeCell (fstT (fstT t)) (sndT (fstT t)) (fstT a) (fstT (sndT a)) (sndT (sndT a))
    (sndT (var 2)) (var 0) (var 1)

theorem degree_cell_at (p e N X Y k i d : PTm n) :
    Γ ⊢[PRAAx] inst3 degreeMatrix i d (pairT (linkData p e N X Y) k) ≐ degreeCell p e N X Y k i d := by
  ipra_eval [degreeMatrix,linkData,subst_degreeCell]

theorem gamma_columns (p e N X Y h k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ N)) :
    Γ ⊢[PRAAx] entry (gammaTable p e N X Y h) k ≐
      columnFirst degreeMatrix h (succ (pw p e*N)) (pairT (linkData p e N X Y) k) := by
  refine (gamma_at _ _ _ _ _ _ _ hk).eqTrans (Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _))
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_linkData]
  refine (link_body_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hd] using [subst_pairT,subst_linkData,GaussianRationalPolynomialProduct.subst_data,
    subst_power,subst_entry]
  rw [← row_body_at]
  exact (contribution_body_at _ _ _ _ _).eqTrans
    ((row_entry _ _ _ _).eqTrans (degree_cell_at _ _ _ _ _ _ _ _)).eqSymm

#print axioms degree_cell_at
#print axioms gamma_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
