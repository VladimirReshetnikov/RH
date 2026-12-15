import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralFraction

/-! Transfer a signed prime-power shift across an exponential denominator by combining the exponents before cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor subst_divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalSyntheticBounds (natCode)
open RationalNormalForm (normalize_well_formed)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)

def shiftedFraction (p u v J X m : PTm n) :=
  normalize (ZT.ofNat (pw p u * entryProduct (blockMap blockProduct p J X m) m))
    (pw p v * divisor p m)
ipra_subst shiftedFraction [subst_normalize,ZT.subst_ofNat,subst_divisor]

theorem cancel_fraction_factor (c x D : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat (c*x)) (c*D) ≐ normalize (ZT.ofNat x) D := by
  have h := Common.one_le_mul _ _ hc hD
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ h)
    (normalize_well_formed _ _ hD) (normalize_preserves_value _ _ h)
    (normalize_preserves_value _ _ hD) h hD ?_
  ipra_lc

theorem shift_fraction (p h u v J X m q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] h+u ≐ q+v) :
    Γ ⊢[PRAAx] multiply (natCode (pw p h)) (shiftedFraction p u v J X m) ≐
      paidFraction p q J X m := by
  have hv := pw_one_le (le_trans Common.one_le_two hp.andE₁) v
  have hd := divisor_positive p m hp
  have eq := ((pw_add p h u).eqSymm.eqTrans (congrAp2 powF sum (.eqRefl p))).eqTrans
    ((pw_add p q v).eqTrans (mul_comm _ _))
  unfold shiftedFraction paidFraction
  refine (scale_fraction _ _ _ (Common.one_le_mul _ _ hv hd)).eqSymm.eqTrans ?_
  ipra_rw [(mul_assoc (pw p h) (pw p u) _).eqSymm,eq,mul_assoc] using [subst_normalize,ZT.subst_ofNat]
  exact cancel_fraction_factor _ _ _ hv hd

theorem shift_fraction_weighted (p h u v J X m q w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (sum : Γ ⊢[PRAAx] h+u ≐ q+v) :
    Γ ⊢[PRAAx] multiply (natCode (pw p h)) (multiply w (shiftedFraction p u v J X m)) ≐
      multiply w (paidFraction p q J X m) := by
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  refine (multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans ?_
  exact (multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (shift_fraction _ _ _ _ _ _ _ _ hp sum))

#print axioms cancel_fraction_factor
#print axioms shift_fraction
#print axioms shift_fraction_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
