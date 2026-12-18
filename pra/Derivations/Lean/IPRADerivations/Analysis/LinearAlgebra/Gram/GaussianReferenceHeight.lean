import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds
import IPRADerivations.Foundations.FiniteQueryDemand

/-! A positive bound for all entries of a Gaussian rational table.
Take the ceiling of each row's largest L1 norm and maximize over
the rows. No shape or denominator certificate is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianCoefficientNameBounds (ceilM subst_ceilM initial_coefficient_bound bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reader : PR 3 := PTm.toPR (entry (var 2) (var 0))
def rowBody : PTm 2 := ceilM reader (fstT (var 1)) (entry (sndT (var 1)) (var 0))
def cap (A b m : PTm n) := succ (finiteMaximum rowBody b (pairT m A))

ipra_subst cap [subst_finiteMaximum]

theorem cap_at (A b m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (cell A i j) (cap A b m) one := by
  have r : Γ ⊢[PRAAx] ap3 reader j zero (entry A i) ≐ cell A i j := by
    simpa [reader,ap3,cell] using toPR_eq (Γ := Γ) (entry (var 2) (var 0) : PTm 3) ![j,zero,entry A i]
  have e : Γ ⊢[PRAAx] inst2 rowBody i (pairT m A) ≐ ceilM reader m (entry A i) := by
    ipra_eval [rowBody]
  have u := le_congr e (.eqRefl _) (finiteMaximum_at rowBody hi)
  exact bounded_radius_mono_one (le_trans u (le_succ_self _)) (bound_congr r (.eqRefl _) (.eqRefl _)
    (initial_coefficient_bound reader _ _ _ hj))

theorem square_cap (A m : PTm n) :
    Γ ⊢[PRAAx] le one (cap A m m) ⋏ entryBounds A m (cap A m m) := by
  refine .andI (Common.one_le_succ _) ?_
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] using [subst_cap,subst_cell]
  exact cap_at _ _ _ _ _ hi hj

#print axioms cap_at
#print axioms square_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (reader rowBody cap subst_cap cap_at square_cap)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
