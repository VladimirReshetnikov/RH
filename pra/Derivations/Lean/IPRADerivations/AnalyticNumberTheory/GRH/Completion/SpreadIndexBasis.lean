import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLocalTests
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # The common basis and measurement from the prime tests

Each prime has its own test coordinates. The rank of the measurement,
the spanning columns and their length bound are independent of those
coordinates, so we can read all three at the prime two. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RepeatedTables (subst_repeatEach)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalFullRankSolver (fullColumns subst_fullColumns full_transpose)
open RationalIndependentColumns (columnCap subst_columnCap cap_metric_congr)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open SpreadColumnBasis (sumWidth sumMetric scalarBasis degreeRoom tested_classes
  subst_sumWidth subst_sumMetric subst_sumBasis subst_degreeRoom repeated_inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_basis {I : Index n} {U : PTm 2} {a : PrimeData (n+1)}
    {S q c Y X k f J z B R L m N y P Z s A W H : PTm n}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c k f J A W H)
    (tests : Γ ⊢[PRAAx] everyPrime I U S q c Y X k f J z B R L m N y P Z s a) :
    let V := scalarBasis S q c Y X k f z B
    Γ ⊢[PRAAx] fullColumns R L m ⋏ fullColumns (transpose V s s) s s ⋏
      columnCap (sumMetric S q c (pw (succ z) f * B)) V s s (natCode H) := by
  intro V
  let M := sumMetric S q c (pw (succ z) f * B)
  have h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      fullColumns (Syn.shift R) (Syn.shift L) (Syn.shift m) ⋏
      fullColumns (Syn.shift V) (Syn.shift s) (Syn.shift s) ⋏
      columnCap (Syn.shift M) (Syn.shift V) (Syn.shift s) (Syn.shift s) (Syn.shift (natCode H))) := by
    dsimp only [V,M,scalarBasis]
    ipra_enter [hp] with [dim,room] using [subst_sumWidth,subst_degreeRoom,subst_sumBasis,
      subst_repeatEach,subst_sumMetric,GaussianRationalSyntheticBounds.subst_natCode]
    have h := tests.allOpen.wk.impE hp
    have measured := a.target.measured_translates hp h.andE₂.andE₁
    have basis := tested_classes hp dim room (repeated_inputs
      (pw_one_le (Common.one_le_succ (Syn.shift z)) (Syn.shift f)) h.andE₁)
    exact .andI measured.andE₁ (.andI basis.andE₁ basis.andE₂.andE₂.andE₁)
  have ht : Γ ⊢[PRAAx] fullColumns R L m ⋏ fullColumns V s s ⋏ columnCap M V s s (natCode H) := by
    ipra_elim h at two with [PhiLower.prime_two] using [Fermat.subst_prime,subst_fullColumns,subst_columnCap]
  exact .andI ht.andE₁ (.andI (full_transpose ht.andE₂.andE₁) ht.andE₂.andE₂)

theorem common_basis {I : Index n} {U : PTm 2} {a : PrimeData (n+1)}
    {S q c Y X k f J z B R L m N y P G Z s A W H : PTm n}
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c k f J A W H)
    (tests : Γ ⊢[PRAAx] everyPrime I U S q c Y X k f J z B R L m N y P Z s a)
    (form : Γ ⊢[PRAAx] matEq (sumMetric S q c (pw (succ z) f * B)) (metricGram G Z m s) s s) :
    let V := scalarBasis S q c Y X k f z B
    Γ ⊢[PRAAx] fullColumns R L m ⋏ fullColumns (transpose V s s) s s ⋏
      columnCap (metricGram G Z m s) V s s (natCode H) := by
  have h := source_basis dim room tests
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (cap_metric_congr form h.andE₂.andE₂))

#print axioms source_basis
#print axioms common_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
