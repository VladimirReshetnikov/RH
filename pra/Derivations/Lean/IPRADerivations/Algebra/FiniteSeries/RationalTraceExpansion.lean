import IPRADerivations.Algebra.FiniteSeries.RationalTraceScaling

/-! # Write the normalized trace as a weighted coordinate sum

Use all t+1 coordinates with weight −1, then repeat coordinate zero
with weight t+1. The common divisor t is applied after summation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (minusOne subst_minusOne negative_minus_multiply multiply_commutative
  multiply_congr add_congr add_commutative)
open RationalNaturalFractions (unitWeight)
open RationalDeterminantPrimeIntegral (integral integral_normalize subst_integral)
open RationalPolynomialPrimeIntegral (coefficients)
open RationalSumLinearity (scaled_term sum_homogeneous)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceIndex (t i : PTm n) := select (eqb i (succ t)) i zero
def traceFactor (t i : PTm n) := select (eqb i (succ t)) minusOne (natCode (succ t))
ipra_subst traceIndex [subst_select,subst_eqb]
ipra_subst traceFactor [subst_select,subst_eqb,subst_minusOne,subst_natCode]

def traceFactors (t : PTm n) :=
  sequence (traceFactor (var 1) (var 0)) (succ (succ t)) t
ipra_subst traceFactors [subst_sequence]

theorem trace_factor_at (t i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ t))) :
    Γ ⊢[PRAAx] entry (traceFactors t) i ≐ traceFactor t i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [subst_traceFactor]

theorem trace_index_lt (t i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ t))) :
    Γ ⊢[PRAAx] lt (traceIndex t i) (succ t) := by
  ipra_cases (eq_or_ne i (succ t)) as [e,ne] with [hi]
  · exact le_congr (congrSucc (select_one _ _ _ (eqb_of_eq e))).eqSymm
      (.eqRefl _) (Common.one_le_succ t)
  · exact le_congr (congrSucc (select_zero _ _ _ (eqb_of_ne ne))).eqSymm
      (.eqRefl _) (Order.lt_of_le_of_ne (Common.le_of_lt_succ hi) ne)

theorem integral_trace_factor (p t i : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] integral p (traceFactor t i) := by
  ipra_cases (eq_or_ne i (succ t)) as [e,ne] with [hp]
  · exact integral_congr _ (select_one _ _ _ (eqb_of_eq e)) (RationalPrimeDivisibility.nat_integral _ _ hp)
  · exact integral_congr _ (select_zero _ _ _ (eqb_of_ne ne))
      (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))

theorem integral_trace_factors (p t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] coefficients p (traceFactors t) (succ (succ t)) := by
  unfold coefficients
  ipra_enter [hi] with [hp] using [Fermat.subst_prime,subst_integral,subst_entry,subst_traceFactors]
  exact integral_congr _ (trace_factor_at _ _ hi) (integral_trace_factor _ _ _ hp)

def traceSummand : PTm 2 :=
  let t := fstT (var 1)
  multiply (traceFactor t (var 0)) (entry (sndT (var 1)) (traceIndex t (var 0)))

theorem trace_summand_at (t Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 traceSummand i (pairT t Y) ≐
      multiply (traceFactor t i) (entry Y (traceIndex t i)) := by
  ipra_congr (multiply (traceFactor (var 0) (var 2)) (entry (var 1) (traceIndex (var 0) (var 2))) : PTm 3)
    with [fst_pair t Y,snd_pair t Y,.eqRefl i] using
      [inst2,traceSummand,subst_multiply,subst_traceFactor,subst_entry,subst_traceIndex]

theorem rational_trace_expansion (Y t : PTm n) :
    Γ ⊢[PRAAx] rationalTrace Y t ≐
      unitWeight (RationalFiniteSum.sum traceSummand (succ (succ t)) (pairT t Y)) t := by
  refine multiply_congr (Prf.eqTrans ?_ (RationalFiniteSum.sum_succ _ _ _).eqSymm) (.eqRefl _)
  refine (add_commutative _ _).eqTrans (add_congr ?_ ?_)
  · refine (negative_minus_multiply _).eqTrans ((sum_homogeneous _ _ _ _).eqSymm.eqTrans ?_)
    refine RationalKernel.sum_eq _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_minusOne]
    refine (scaled_term _ _ _ _).eqTrans (Prf.eqTrans ?_ (trace_summand_at _ _ _).eqSymm)
    have h := eqb_of_ne (Common.ne_of_lt hi)
    simp only [RationalFiniteSum.term,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact multiply_congr (select_zero _ _ _ h).eqSymm
      (entry_congr (.eqRefl _) (select_zero _ _ _ h).eqSymm)
  · refine (multiply_commutative _ _).eqTrans (Prf.eqTrans ?_ (trace_summand_at _ _ _).eqSymm)
    have h : Γ ⊢[PRAAx] eqb (succ t) (succ t) ≐ one := eqb_of_eq (.eqRefl _)
    exact multiply_congr (select_one _ _ _ h).eqSymm
      (entry_congr (.eqRefl _) (select_one _ _ _ h).eqSymm)

#print axioms trace_index_lt
#print axioms integral_trace_factors
#print axioms rational_trace_expansion

end LeanProofs.IPRA.Algebra.FiniteSeries
