import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFiniteFamily
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFinitePartLog

/-! # Retain a known logarithmic price under a tail condition

When a rational number is integral beyond the cutoff, removing the
large primes leaves its denominator unchanged before reduction. Thus
the finite part satisfies the same upper bound, without rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open BinomialLcm (dvd_of_all_val_le)
open FactorVector (subst_val)
open RationalDeterminantPrimeIntegral (integralTerms subst_integral denominator_valuation_zero)
open RationalLogarithmRate (scalarFactors under under_mono subst_under)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (integralTail integralFactors subst_integralTail subst_integralFactors)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalValueClearing (fraction_cross)
open Valuation (prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D i m u N z : PTm n} {f : PTm 2} {A : ZB}

theorem keep_denominator (h : Γ ⊢[PRAAx] integralTail q N) :
    Γ ⊢[PRAAx] keep N (denominatorOf q) ≐ denominatorOf q := by
  have den := Common.pos_of_one_le (denominator_positive (Γ := Γ) q)
  have pos := Common.pos_of_one_le (positive (Γ := Γ) N (denominatorOf q))
  refine le_antisymm (dvd_le' pos (divides N (denominator_positive _)) den)
    (dvd_le' den (dvd_of_all_val_le den pos ?_) pos)
  ipra_enter [on] using [subst_val,subst_keep,subst_denominatorOf]
  ipra_scope p sh Δ shifting [q,N]
  have hp := prime_of_isP on
  ipra_cases lt_or_le p N' as [hi,late] with [hp]
  · exact le_congr (.eqRefl _) (kept _ hp hi).eqSymm (le_refl _)
  have no := (h.allOpen.wk.wk.impE hp).impE late
  exact le_congr (denominator_valuation_zero _ _ hp no).eqSymm (.eqRefl _) (zero_le _)

theorem under_part {a : ZT n} (h : Γ ⊢[PRAAx] integralTail q N)
    (price : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf (part N q))) (denominatorOf (part N q)) D a := by
  have small := dvd_le' (Common.pos_of_one_le (positive _ _)) (divides N price.andE₁.andE₁)
    (Common.pos_of_one_le price.andE₁.andE₁)
  have e := fraction_cross (keep N (zabs (numeratorOf q))) (positive (Γ := Γ) N (denominatorOf q))
  exact under_mono (.andI (live _ _) (denominator_positive _)) price
    (le_congr (((congrMul (.eqRefl _) (keep_denominator h)).eqSymm.eqTrans e).eqSymm)
      (.eqRefl _) (mul_le_mul_left (denominatorOf (part N q)) small))

theorem tail_at (h : Γ ⊢[PRAAx] integralFactors f m u N) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integralTail (inst2 f i u) N := by
  unfold integralTail
  ipra_enter [hp,hn] with [hi] using [subst_inst2]
  have a := (h.allOpen.wk.wk.impE hp).impE hn
  have at_i := a.allE (Syn.shift i)
  simp [subst_integral,subst_inst2] at at_i
  exact at_i.impE hi

theorem factors_of_integral (cost : Γ ⊢[PRAAx] scalarFactors f A m u D z)
    (h : Γ ⊢[PRAAx] integralFactors f m u N) :
    Γ ⊢[PRAAx] scalarFactors (family f) A m (pairT N u) D z := by
  unfold scalarFactors
  ipra_enter [hi] with [h] using [subst_pairT,subst_integralFactors]
  ipra_rw [entry] using [subst_under,subst_zabs,subst_numeratorOf,subst_denominatorOf]
  exact under_part (tail_at h hi) (cost.allOpen.wk.impE hi)

#print axioms keep_denominator
#print axioms under_part
#print axioms factors_of_integral

end LeanProofs.IPRA.Analysis.RationalFinitePart
