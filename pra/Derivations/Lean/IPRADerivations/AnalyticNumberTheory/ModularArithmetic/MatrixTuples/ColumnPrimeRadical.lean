import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovInduction
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.InductTactics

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
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open Primes (prime)
open PackedRectangle (subst_frameTest)
open RationalFiniteSum (sum subst_sum)
open RationalProjectedEnergy (cosetIndex cosetData subst_cosetData)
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

/-- Sum a tuple function on a two-sided translate of the width-b radical. -/
def radicalCosetSum (f : PTm 2) (p N b i j y : PTm n) :=
  let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
  let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
  sum (moved idx f) (pw (pw p b) (monus N b)) (pairT x y)

ipra_subst radicalCosetSum [subst_sum,subst_cosetData,subst_radicalData,Tuple.subst_args]

/-- One formula covers every proper width and every pair of translates. -/
def vanishingRadicals (f : PTm 2) (p N y : PTm n) :=
  let q := Syn.shift (Syn.shift (Syn.shift p))
  let d := Syn.shift (Syn.shift (Syn.shift N))
  let z := Syn.shift (Syn.shift (Syn.shift y))
  let m := Tuple.total q d one
  Fm.all (Fm.all (Fm.all (le one (var 2) ⟶ lt (var 2) d ⟶ lt (var 1) m ⟶ lt (var 0) m ⟶
    radicalCosetSum f q d (var 2) (var 1) (var 0) z ≐ scalarZero)))

ipra_subst vanishingRadicals [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_radicalCosetSum,
  subst_scalarZero]

theorem vanishingRadicals_at {f : PTm 2} {y : PTm n} (h : Γ ⊢[PRAAx] vanishingRadicals f p N y)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    Γ ⊢[PRAAx] radicalCosetSum f p N b i j y ≐ scalarZero := by
  ipra_elims h at [b,i,j] with [hb,hl,hi,hj] using
    [vanishingRadicals,Tuple.subst_total,subst_radicalCosetSum,subst_scalarZero]

theorem prime_dimension_radical (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] prime N)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one)) :
    Γ ⊢[PRAAx] radicalCosetSum (tuplePacket degreeCode lowerCode) p N b i j
      (tupleData p N (canonicalData p N)) ≐ scalarZero :=
  canonical_krylov_radical hf hb h hi hj (prime_full_krylov p hn)

theorem prime_dimension_radicals (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] prime N) :
    Γ ⊢[PRAAx] vanishingRadicals (tuplePacket degreeCode lowerCode) p N
      (tupleData p N (canonicalData p N)) := by
  have hf : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn.andE₁) hp)
  unfold vanishingRadicals
  ipra_enter [hb,hl,hi,hj] with [hf,hn] using [subst_field,Fermat.subst_prime,Tuple.subst_total,
    subst_radicalCosetSum,subst_tupleData,subst_canonicalData,subst_scalarZero]
  exact prime_dimension_radical hf hn hb hl hi hj

#print axioms vanishingRadicals_at
#print axioms prime_dimension_radicals
#print axioms prime_full_krylov
#print axioms prime_dimension_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
