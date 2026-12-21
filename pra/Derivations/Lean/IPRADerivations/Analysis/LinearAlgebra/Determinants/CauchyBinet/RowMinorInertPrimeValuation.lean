import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorSupport
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInertPrimeNorm

/-!
# The exact inert-prime charge of an actual retained value minor

The original support bit supplies nonvanishing of the computed
Gaussian rational minor. At an inert Gaussian prime its squared
norm valuation has the residue-degree multiplier two, with the local
charge computed from the same minor's cleared coordinates.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRowMinorInertPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinor (minorDet)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorSupport (minorSupportBit minor_nonzero_of_support)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianScalarDeterminant (scalar_det_canonical)
open GaussianRationalMetric (qnormSq)
open GaussianRationalInertPrimeNorm (coefficientValuation squared_norm_valuation)
open RationalPrimeValuation (nonzero value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compatibility name for the selected determinant in the valuation formulas. -/
abbrev retainedMinor (A b N j : PTm n) : PTm n := minorDet A b N j

theorem retained_minor_valuation (A b N j p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] par p ≐ one)
    (hi : Γ ⊢[PRAAx] par (half p) ≐ one) (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one) :
    let q := retainedMinor A b N j
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (ZT.ofNat two * coefficientValuation p q) :=
  squared_norm_valuation p (retainedMinor A b N j) hp ho hi (scalar_det_canonical _ _)
    (minor_nonzero_of_support hs)

theorem retained_minor_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 4) ⟶ par (var 4) ≐ one ⟶ par (half (var 4)) ≐ one ⟶
      minorSupportBit (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      let q := retainedMinor (var 0) (var 1) (var 2) (var 3)
      nonzero (qnormSq q) ⋏ ZT.eq (value (var 4) (qnormSq q)) (ZT.ofNat two * coefficientValuation (var 4) q)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI
    (retained_minor_valuation _ _ _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianRowMinorInertPrimeValuation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorInertPrimeValuation

export LeanProofs.IPRA.Analysis.GaussianRowMinorInertPrimeValuation
  (retainedMinor retained_minor_valuation retained_minor_valuation_closed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorInertPrimeValuation
