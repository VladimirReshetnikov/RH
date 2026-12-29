import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovInduction
import IPRADerivations.Core.EuclidLemma

/-! # Unconditional cancellation for a prime ambient dimension

In prime dimension an independent family of blocks of width at
least two and at most half the dimension cannot fill the space.
The field characteristic and the dimension may be different primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open Primes (prime)
open PackedRectangle (subst_frameTest)
open RationalFiniteSum (sum)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b i j : PTm n}

theorem prime_full_krylov (p : PTm n) (hn : Γ ⊢[PRAAx] prime N) :
    Γ ⊢[PRAAx] fullKrylovCosets p N := by
  unfold fullKrylovCosets
  ipra_enter [hl] with [hn] using [Fermat.subst_prime,Tuple.subst_total,subst_fullKrylovAt]
  ipra_enter [_hg,hb] with [hn,hl] using [Fermat.subst_prime,Tuple.subst_total,subst_fullKrylovAt]
  have proper := half_proper (le_trans Common.one_le_two hb) hl
  unfold fullKrylovAt
  ipra_enter [e,_f] with [hn,hb,proper] using [Fermat.subst_prime,subst_frameTest,subst_orbitBlocks,
    subst_cosetSum,subst_canonicalData]
  have eq := prime_eq_of_dvd hn hb (dvd_of_multiple e.eqSymm)
  exact lt_irrefl _ _ (lt_congr eq (.eqRefl _) proper)

theorem prime_dimension_radical (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] prime N)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero :=
  canonical_krylov_radical hf hb h hi hj (prime_full_krylov p hn)

#print axioms prime_full_krylov
#print axioms prime_dimension_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
