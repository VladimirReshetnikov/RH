import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicNewton

/-! # Characteristic coefficients from traces of positive powers

For coefficient j, follow the recurrence diagonally. After r steps the
column direction is the (j+1−r)-th power. The initial variation coefficient
vanishes for every direction, so the only trace inputs are powers 1 to j.
A second, bounded induction accumulates the common coefficient prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial polynomial_monic)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalMatrixTrace (trace subst_trace)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B i m r j : PTm n}

private def powerInitial : PTm 1 := identityTable (sndT (var 0))
private def powerStep : PTm 3 := matrixProduct (fstT (var 2)) (var 1) (sndT (var 2))
def power (A m j : PTm n) := ap2 (rec2 powerInitial powerStep) j (pairT A m)
ipra_subst power

theorem power_zero (A m : PTm n) :
    Γ ⊢[PRAAx] power A m zero ≐ identityTable m := by
  ipra_eval [power,powerInitial,subst_identityTable]

theorem power_succ (A m j : PTm n) :
    Γ ⊢[PRAAx] power A m (succ j) ≐ matrixProduct A (power A m j) m := by
  ipra_eval [power,powerStep,subst_matrixProduct]

def sameTraces (A B m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  trace (power (Syn.shift A) (Syn.shift m) (succ (var 0))) (Syn.shift m) ≐
    trace (power (Syn.shift B) (Syn.shift m) (succ (var 0))) (Syn.shift m))
def samePrefix (A B m j : PTm n) := Fm.all (lt (var 0) (Syn.shift j) ⟶
  entry (polynomial (Syn.shift A) (Syn.shift m)) (var 0) ≐
    entry (polynomial (Syn.shift B) (Syn.shift m)) (var 0))

ipra_subst sameTraces [Syn.subst_shift,Syn.shift_subst]
ipra_subst samePrefix [Syn.subst_shift,Syn.shift_subst]

theorem trace_at (h : Γ ⊢[PRAAx] sameTraces A B m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] trace (power A m (succ i)) m ≐ trace (power B m (succ i)) m := by
  unfold sameTraces at h
  ipra_specialize h at i as e with [hi] using [subst_trace,subst_power]
  exact e

theorem prefix_at (h : Γ ⊢[PRAAx] samePrefix A B m j) (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] entry (polynomial A m) i ≐ entry (polynomial B m) i := by
  unfold samePrefix at h
  ipra_specialize h at i as e with [hi] using [subst_entry,subst_polynomial]
  exact e

private theorem diagonal (h : Γ ⊢[PRAAx] sameTraces A B m)
    (hj : Γ ⊢[PRAAx] le j m) (prev : Γ ⊢[PRAAx] samePrefix A B m j)
    (hr : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] entry (buffer A (power A m (succ (monus j r))) m) r ≐
      entry (buffer B (power B m (succ (monus j r))) m) r := by
  ipra_induct_upto r (trivial) using [subst_entry,subst_buffer,subst_power]
  · exact (coefficient_zero _ _ _).eqTrans (coefficient_zero _ _ _).eqSymm
  · ipra_step [ih,ht] with [hr,hj,h,prev] using [subst_entry,subst_buffer,subst_power,
      subst_samePrefix,subst_sameTraces]
    ipra_scope t sh Δ shifting [A,B,j,m]
    have hjt := le_trans ht hr
    have hmt := le_trans hjt hj
    have d := Common.monus_succ_of_lt hjt
    have u := le_congr d (.eqRefl _) (le_trans (Common.monus_le_self _ _) hj)
    have e := trace_at h u
    ipra_rw [d,power_succ A' m' (succ (monus j' (succ t))),
      power_succ B' m' (succ (monus j' (succ t)))] at ih using [subst_entry,subst_buffer,subst_power]
    exact (coefficient_step _ _ hmt).eqTrans ((qadd_congr ih (qmul_congr e (prefix_at prev hjt))).eqTrans
      (coefficient_step _ _ hmt).eqSymm)

theorem next_coefficient (h : Γ ⊢[PRAAx] sameTraces A B m)
    (hj : Γ ⊢[PRAAx] le j m) (prev : Γ ⊢[PRAAx] samePrefix A B m j) :
    Γ ⊢[PRAAx] entry (polynomial A m) j ≐ entry (polynomial B m) j := by
  ipra_cases lt_or_eq_of_le (zero_le j) as [p,e] with [h,hj,prev]
  · have v := diagonal h hj prev (le_refl j)
    ipra_rw [monus_self,power_succ A m zero,power_succ B m zero,power_zero A m,power_zero B m] at v using
      [subst_entry,subst_buffer,subst_power,subst_matrixProduct]
    exact recover hj p v
  · ipra_rw [← e] using [subst_entry]
    exact (polynomial_monic _ _).eqTrans (polynomial_monic _ _).eqSymm

private theorem extend (h : Γ ⊢[PRAAx] samePrefix A B m j)
    (e : Γ ⊢[PRAAx] entry (polynomial A m) j ≐ entry (polynomial B m) j) :
    Γ ⊢[PRAAx] samePrefix A B m (succ j) := by
  unfold samePrefix
  ipra_enter [hi] with [h,e] using [subst_entry,subst_polynomial,subst_samePrefix]
  have b := (succ_monus_succ _ _).eqSymm.eqTrans hi
  ipra_cases lt_or_eq_of_le b as [p,q] with [h,e]
  · exact prefix_at h p
  · ipra_rw [q] using [subst_entry]
    exact e

theorem common_prefix (h : Γ ⊢[PRAAx] sameTraces A B m) (hj : Γ ⊢[PRAAx] le j (succ m)) :
    Γ ⊢[PRAAx] samePrefix A B m j := by
  ipra_binduct_upto j using [subst_samePrefix]
  · unfold samePrefix
    ipra_enter [hi] using [subst_entry,subst_polynomial]
    exact .botE _ (succ_ne_zero (le_antisymm hi (zero_le _)))
  · ipra_step [ih,hi] with [hj,h] using [subst_samePrefix,subst_sameTraces]
    exact extend ih (next_coefficient h ((succ_monus_succ _ _).eqSymm.eqTrans (le_trans hi hj)) ih)

theorem coefficient_of_traces (h : Γ ⊢[PRAAx] sameTraces A B m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] entry (polynomial A m) j ≐ entry (polynomial B m) j :=
  prefix_at (common_prefix h (le_refl _)) ((succ_monus_succ _ _).eqTrans hj)

#print axioms power_zero
#print axioms power_succ
#print axioms next_coefficient
#print axioms common_prefix
#print axioms coefficient_of_traces

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
