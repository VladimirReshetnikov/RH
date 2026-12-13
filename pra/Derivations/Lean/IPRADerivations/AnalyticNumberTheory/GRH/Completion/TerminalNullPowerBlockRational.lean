import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockNumerator

/-! Split the original normalized coefficient as an exact rational
product. The denominator is p^m m! for m exponential slots, regardless
of the number of occurrences in their coupling powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1840000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalRepresentations (represents_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (divisor subst_divisor divisor_positive)
open ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_fraction (z x d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat (z*x)) d ≐
      multiply (normalize (ZT.ofNat z) one) (normalize (ZT.ofNat x) d) := by
  have h := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (Γ := Γ) (ZT.ofNat z) one (le_refl _))
    (normalize_preserves_value (ZT.ofNat x) d hd)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (multiply_guard _ _) (normalize_preserves_value _ _ hd) h hd (Common.one_le_mul _ _ (le_refl _) hd) ?_
  ipra_lc

def powerFraction (p W D J A X m t : PTm n) :=
  normalize (ZT.ofNat (pw p (powerWhole p W D J A m t) *
    gradeInput (blockMap blockProduct p J X m) m)) (divisor p m)
ipra_subst powerFraction [subst_normalize,ZT.subst_ofNat,subst_divisor]

def powerWeight (p W D J A X m t w : PTm n) :=
  multiply w (normalize (ZT.ofNat (powerTail p W D J A X m t)) one)
ipra_subst powerWeight [subst_multiply,subst_normalize,ZT.subst_ofNat]

theorem power_weight_integral (p W D J A X m t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] integral p w) :
    Γ ⊢[PRAAx] integral p (powerWeight p W D J A X m t w) :=
  integral_multiply _ _ _ hp hw (integral_normalize _ _ _ hp (le_refl _) (not_dvd_one hp.andE₁))

theorem power_fraction_split (p W D J A X m t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply w (powerFraction p W D J A X m t) ≐
      multiply (powerWeight p W D J A X m t w) (gradedExponentialTerm p W D
        (blockMap blockLast p J A m) (blockMap blockLast p J X m) m) := by
  refine Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm
  apply multiply_congr (.eqRefl _)
  unfold powerFraction
  ipra_rw [power_numerator p W D J A X m t hp hW hD] using [subst_normalize,ZT.subst_ofNat]
  exact scale_fraction _ _ _ (divisor_positive p m hp)

#print axioms scale_fraction
#print axioms power_weight_integral
#print axioms power_fraction_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
