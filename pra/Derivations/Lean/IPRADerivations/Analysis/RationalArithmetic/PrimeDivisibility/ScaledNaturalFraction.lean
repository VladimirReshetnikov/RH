import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedFraction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions

/-! # Collecting natural factors and clearing a scaled rational fraction

For an integral multiplier, clearing p^u D against p^v costs at most
u + vₚ(D) − v additional factors of p, truncated at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalNaturalFractions

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul)
open RationalPrimeValuation (val_prime_power)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalPrimeDivisibility (graded_fraction_integral)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem collect_natural (a D x y : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (natCode y) (normalize (ZT.ofNat (a*x)) D) ≐
      multiply (normalize (ZT.ofNat a) D) (natCode (x*y)) := by
  refine (scale_fraction _ _ _ hD).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ ((scale_fraction (x*y) a D hD).eqTrans (multiply_commutative _ _))
  have eq : Γ ⊢[PRAAx] y*(a*x) ≐ x*y*a := by ipra_ring
  ipra_rw [eq] using [subst_normalize,ZT.subst_ofNat]

theorem integral_insert (p c w t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] integral p w)
    (ht : Γ ⊢[PRAAx] integral p (multiply c t)) :
    Γ ⊢[PRAAx] integral p (multiply c (multiply w t)) := by
  refine integral_congr _ ?_ (integral_multiply _ _ _ hp hw ht)
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  exact (multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans
    (multiply_associative _ _ _)

theorem integral_scaled_fraction (p u v D c k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] integral p c) (paid : Γ ⊢[PRAAx] le (u + val p D) (k + v)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k))
      (multiply c (normalize (ZT.ofNat (pw p v)) (pw p u * D)))) := by
  have hv := pw_one_le (le_trans Common.one_le_two hp.andE₁) u
  have hd := Common.one_le_mul _ _ hv hD
  have eq := (val_mul hp (Common.pos_of_one_le hv) (Common.pos_of_one_le hD)).eqTrans
    (congrAdd (val_prime_power _ _ hp) (.eqRefl _))
  refine integral_insert _ _ _ _ hp hc ?_
  refine integral_congr _ (scale_fraction _ _ _ hd).eqSymm ?_
  have powEq : Γ ⊢[PRAAx] pw p k * pw p v ≐
      pw p (k + v) * one :=
    (pw_add _ _ _).eqSymm.eqTrans (Common.mul_one_right _).eqSymm
  ipra_rw [powEq] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact graded_fraction_integral _ _ _ _ hp hd (le_congr eq.eqSymm (.eqRefl _) paid)

#print axioms collect_natural
#print axioms integral_insert
#print axioms integral_scaled_fraction

end LeanProofs.IPRA.Analysis.RationalNaturalFractions
