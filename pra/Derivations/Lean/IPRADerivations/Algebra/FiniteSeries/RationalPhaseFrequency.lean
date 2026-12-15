import IPRADerivations.Algebra.FiniteSeries.RationalPhaseOrbit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalUnitPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-! # Summing phase traces at a fixed frequency

A unit frequency permutes a complete cycle. At frequency zero all
terms give the original trace, even for noncanonical input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply recode recode_equal multiply_guard)
open RationalDivision (multiply_recode_left)
open RationalAlgebra (multiply_congr add_congr negative_congr)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phase_zero_entry (m Z i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (phaseVector m zero Z) i ≐ recode (entry Z i) := by
  have pos := le_trans (Common.one_le_succ i) hi
  have e := (congrAp2 remF (zero_add i) (.eqRefl m)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le pos) hi).andE₂
  exact (entry_congr (.eqRefl _) e.eqSymm).eqTrans (cyclic_basis_rotation m zero Z i pos hi)

theorem phase_zero_trace (s Z : PTm n) :
    Γ ⊢[PRAAx] rationalTrace (phaseVector (succ s) zero Z) s ≐ rationalTrace Z s := by
  have total : Γ ⊢[PRAAx] rationalAtOne (phaseVector (succ s) zero Z) (succ s) ≐
      rationalAtOne Z (succ s) := by
    refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
    unfold RationalFiniteSum.termwiseEq
    ipra_enter [hi] using [RationalArgmin.subst_rationalEq,RationalFiniteSum.subst_term,subst_phaseVector]
    simp only [RationalFiniteSum.term,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact RationalArgmin.rationalEq_congr (phase_zero_entry _ _ _ hi).eqSymm (.eqRefl _) (recode_equal _)
  exact multiply_congr (add_congr ((multiply_congr (phase_zero_entry _ _ _ (Common.one_le_succ s))
    (.eqRefl _)).eqTrans (multiply_recode_left _ _)) (negative_congr total)) (.eqRefl _)

def frequencyData (s a Z : PTm n) := pairT (pairT s a) Z
ipra_subst frequencyData

def frequencyBody : PTm 2 :=
  let s := fstT (fstT (var 1))
  let a := sndT (fstT (var 1))
  rationalTrace (phaseVector (succ s) (rem (a * var 0) (succ s)) (sndT (var 1))) s

def frequencySum (s a Z : PTm n) :=
  RationalFiniteSum.sum frequencyBody (succ s) (frequencyData s a Z)
ipra_subst frequencySum [RationalFiniteSum.subst_sum,subst_frequencyData]

theorem frequency_at (s a Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 frequencyBody i (frequencyData s a Z) ≐
      rationalTrace (phaseVector (succ s) (rem (a*i) (succ s)) Z) s := by
  have d := fst_pair (Γ := Γ) (pairT s a) Z
  ipra_congr (rationalTrace (phaseVector (succ (var 0)) (rem (var 1 * var 2) (succ (var 0)))
      (var 3)) (var 0) : PTm 4)
    with [d.fstE,d.sndE,.eqRefl i,snd_pair (pairT s a) Z]
    using [inst2,frequencyBody,frequencyData,subst_rationalTrace,subst_phaseVector,rem,subst_ap2]

theorem unit_frequency (s a Z : PTm n) (hs : Γ ⊢[PRAAx] le two (succ s))
    (ha : Γ ⊢[PRAAx] gcd a (succ s) ≐ one) :
    Γ ⊢[PRAAx] frequencySum s a Z ≐ scalarZero := by
  refine Prf.eqTrans ?_ (phase_trace_sum_zero s Z)
  refine (RationalUnitPermutation.sum_eq_of_unit _ _ _ _ _ _ hs ha ?_).eqSymm
  ipra_enter [_hi] using [subst_pairT,subst_inst2,subst_frequencyData,rem,subst_ap2]
  refine (sample_trace_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (frequency_at _ _ _ _).eqSymm)
  ipra_rw [phase_orbit_at] using [subst_rationalTrace]

theorem prime_frequency (s a Z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (succ s))
    (ha : Γ ⊢[PRAAx] le one a) (hlt : Γ ⊢[PRAAx] lt a (succ s)) :
    Γ ⊢[PRAAx] frequencySum s a Z ≐ scalarZero :=
  unit_frequency _ _ _ hp.andE₁ (CoprimeModulus.cop_symm (Common.pos_of_two_le hp.andE₁)
    (gcd_prime hp (ModularArithmetic.not_dvd_of_lt ha hlt)))

theorem zero_frequency (s Z : PTm n) :
    Γ ⊢[PRAAx] frequencySum s zero Z ≐ multiply (rationalTrace Z s) (natCode (succ s)) := by
  refine Prf.eqTrans ?_ (RationalSumConstants.sum_constant _ _ (multiply_guard _ _))
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_inst2,subst_frequencyData,subst_rationalTrace]
  refine (frequency_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (phase_zero_trace _ _))
  ipra_rw [zero_mul,rem_zero] using [subst_rationalTrace,subst_phaseVector]

#print axioms prime_frequency
#print axioms zero_frequency

end LeanProofs.IPRA.Algebra.FiniteSeries
