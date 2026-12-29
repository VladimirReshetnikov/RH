import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimeRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimeRankWindow
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricOrbitSeparation

/-! # Radical sums and powered orbit separation at the same rank

Both level primes give cancellation at every proper rank. Once
the exceptional prime is known, a suitable level prime also
separates all powered exponents at this rank. -/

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
open BertrandRank (primeRank primeRank_spec)
open GeometricResidues (suitable separate_powers)
open RationalFiniteSum (sum)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x p ℓ b i j : PTm n}

theorem prime_rank_radical (hx : Γ ⊢[PRAAx] le one x) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] lt b (primeRank x))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p (primeRank x) one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p (primeRank x) one)) :
    let N := primeRank x
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let y := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT y (tupleData p N (canonicalData p N))) ≐ scalarZero := by
  have hn := (primeRank_spec x hx).andE₂.andE₂.andE₁
  have f : Γ ⊢[PRAAx] field p (primeRank x) :=
    .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn.andE₁) hp)
  exact prime_dimension_radical f hn hb h hi hj

theorem prime_rank_separation (u : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] prime ℓ)
    (good : Γ ⊢[PRAAx] suitable p (primeRank x) ℓ)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (primeRank x)) :
    let M := monus (pw p (primeRank x)) one
    Γ ⊢[PRAAx] neg (rem (pw ℓ u*pw p i) M ≐ rem (pw ℓ u*pw p j) M) :=
  separate_powers u hp.andE₁ (primeRank_spec x hx).andE₂.andE₂.andE₁ he good hij hj

#print axioms prime_rank_radical
#print axioms prime_rank_separation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
