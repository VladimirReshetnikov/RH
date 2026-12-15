import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralShift

/-! Absorb the excess of two signed shifts into a natural scalar. Cross multiplication avoids separate positivity conditions on the signed exponents. -/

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
open TerminalJetExponential (divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalSyntheticBounds (natCode)
open RationalNormalForm (normalize_well_formed)
open RationalIntegerNormalization (normalize_preserves_value)

theorem shifted_fraction_absorb (p u v u' v' J Z m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] u + v' ≐ e + u' + v) :
    Γ ⊢[PRAAx] shiftedFraction p u v J Z m ≐
      multiply (natCode (pw p e)) (shiftedFraction p u' v' J Z m) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hd := divisor_positive p m hp
  have a := Common.one_le_mul _ _ (pw_one_le pos v) hd
  have b := Common.one_le_mul _ _ (pw_one_le pos v') hd
  have cross := ((pw_add p u v').eqSymm.eqTrans (congrAp2 powF h (.eqRefl p))).eqTrans
    ((pw_add p (e + u') v).eqTrans (congrMul (pw_add p e u') (.eqRefl _)))
  unfold shiftedFraction
  refine Prf.eqTrans ?_ (scale_fraction _ _ _ b)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ a)
    (normalize_well_formed _ _ b) (normalize_preserves_value _ _ a)
    (normalize_preserves_value _ _ b) a b ?_
  ipra_lc 𝔞 (entryProduct (blockMap blockProduct p J Z m) m) * 𝔞 (divisor p m) * natEq cross

#print axioms shifted_fraction_absorb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
