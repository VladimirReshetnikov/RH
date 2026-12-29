import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidueValuation

/-! # Primitive coordinates of a rational shift at a prime

For a rational z, take the least power r of p making r z integral.
Its residue s at any positive precision gives coordinates [r : s]
that cannot both vanish modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalPrimeDivisibility (scalarResidue cleared_atLeast_of_scalar_residue)
open RationalPrimeValuationOrder (clearExp clearExp_integral clearExp_le_iff_atLeast atLeast_congr_bound)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k : PTm n}

theorem cleared_scalar_integral (z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (clearExp p z))) z) := by
  ipra_rw [← pPow_code p (clearExp p z)] using [subst_integral,subst_multiply]
  exact clearExp_integral p z hp

theorem primitive_clearing (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) :
    let r := pw p (clearExp p z)
    let s := scalarResidue p k (multiply (natCode r) z)
    Γ ⊢[PRAAx] le one (rem r p) ⋎ le one (rem s p) := by
  intro r s
  ipra_cases zero_or_succ (clearExp p z) as [hz,hs] with [hp,hk]
  · have e := (congrAp2 powF hz (.eqRefl p)).eqTrans (pw_zero p)
    have small := (Division.div_mod_of_lt (Common.pos_of_two_le hp.andE₁)
      (show _ ⊢[PRAAx] lt one p from hp.andE₁)).andE₂
    exact .orI₁ (le_congr (.eqRefl _) ((rem_of_eq e).eqTrans small).eqSymm (le_refl one))
  refine .orI₂ ?_
  ipra_cases zero_or_succ (rem s p) as [zeroRem,pos] with [hp,hk,hs]
  · have d := (congrAp2 remF (.eqRefl s) (Common.pw_one p)).eqTrans zeroRem
    have v := cleared_atLeast_of_scalar_residue p k one z hp hk (cleared_scalar_integral z hp) d
    have bound := (clearExp_le_iff_atLeast p z (pred (clearExp p z))).iffMpr
      (atLeast_congr_bound ((zero_add _).eqTrans
        (hs.eqTrans ((succ_eq_add_one _).eqTrans (add_comm _ _)))) v)
    exact le_lt_absurd _ bound (Common.pred_lt hs)
  exact Order.zero_lt_of_eq_succ pos

#print axioms cleared_scalar_integral
#print axioms primitive_clearing

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
