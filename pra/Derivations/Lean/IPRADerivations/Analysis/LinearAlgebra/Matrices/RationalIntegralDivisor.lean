import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # Dividing a Gram power by an integer supported beyond the cutoff

The multiplier is unchanged. Outside its support the prescribed
order can pay for the divisor. This leaves the entire residual
Gram order available at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (divide)
open RationalFactorialIntegral (value_natCode)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (divisor)
open RationalLocalClearing (gram_nonzero)
open RationalPrimeValuation (value nonzero value_power)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {Γ : List (Fm PTm 1)} (f : ZT 2) (X L r e N T : PTm 1) {p : PTm 1}

theorem integral_divisor_floor (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r)
    (unit : Γ ⊢[PRAAx] divisor X L r ≐ one) (ht : Γ ⊢[PRAAx] le one T)
    (early : Γ ⊢[PRAAx] lt p N ⟶ (val p T ≐ zero))
    (late : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,var 0] + ZT.ofNat (val p T)) (ZT.ofNat zero)) :
    let G := divide (power (determinant (gram X L r) r) e) (natCode T)
    Γ ⊢[PRAAx] nonzero G ⋏ zle (f.subst ![p,var 0] + ZT.ofNat e * residual p X L r)
      (value p G + value p (multiplier f X L r scalarOne e N)) := by
  intro G
  have inside : Γ ⊢[PRAAx] lt p N ⟶
      zle (f.subst ![p,var 0] + ZT.ofNat (val p T)) (f.subst ![p,var 0]) := by
    refine .impI ?_
    ipra_zle 0 with -natEq (early.wk.impE Prf.hyp0)
  have floor := unit_multiplier_floor_of_le f X L r e N _ hp rank unit inside late
  have scaled := value_power p (determinant (gram X L r) r) e hp (gram_nonzero rank)
  have nat := value_natCode p T hp ht
  have ratio := value_divide p _ _ hp scaled.andE₁ nat.andE₁
  refine .andI ratio.andE₁ ?_
  unfold G
  ipra_zle zsl floor with ZT.toZ_eq ratio.andE₂ + ZT.toZ_eq scaled.andE₂ -
    ZT.toZ_eq nat.andE₂ + 𝔞 e * ZT.toZ_eq (gram_order hp rank).andE₂

#print axioms integral_divisor_floor

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
