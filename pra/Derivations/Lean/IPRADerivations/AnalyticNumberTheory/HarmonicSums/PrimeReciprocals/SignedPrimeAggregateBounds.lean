import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAlgebraicSlots
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFiniteCorrection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePadding

/-! # Aggregate bounds at the primes in a finite chart

Only two inequalities are needed after adding the valuation columns.
Both retain the paired order correction and the exact dyadic allowance.
The lift correction is restricted to the primes in the chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalEmbeddingSource (fees)
open PolynomialBisection (zle_congr)
open RationalChainVolume (multiplier)
open RationalFinitePart (regular_family)
open RationalLiftChainExchange (nonzero_ratProd)
open RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open RationalProductValues (pairedOrder regular)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power)
open SignedPrimePadding (reserve reserve_fees)

variable {Γ : List (Fm PTm 1)} {M : PTm 2} {q p c m n j v u N K J : PTm 1}
  {a g R b l : ZB} {A : Family}

def orderBase (q p n : PTm 1) := scalarProduct (natCode (var 1)) n (pairedOrder q p (num 4))

def aggregateBounds (A : Family) (a g R : ZB) (M : PTm 2) (u q p n j v m c N : PTm 1) :=
  let table := combine (fees R one m) (A.feeSum n) v
  let correction := multiplier (RationalFinitePart.family M) (orderBase q p n) v m (pairT N u)
  localBounds a table correction c N (var 0) ⋏
    localBounds g (squareRow A j) (power (orderBase q p j) two) c N (var 0)

private theorem reserve_test (W : ZB) {Q : PTm 1}
    (h : Γ ⊢[PRAAx] localBounds a (combine (fees R one m) b v) Q c N (var 0)) :
    Γ ⊢[PRAAx] localBounds a (combine (fees (reserve R W) one m) b v) Q c N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp]
  ipra_scope p₀ sh Δ
  refine zle_congr rfl ?_ ((h.allOpen.wk.wk.impE hi).impE hp)
  have eq : ZT.toZ Δ ((combine (fees R one m) b v).val p₀ (var 1)) =
      ZT.toZ Δ ((combine (fees (reserve R W) one m) b v).val p₀ (var 1)) := by
    rw [ZT.toZ_eq (combine_at _ _ _ _ _), ZT.toZ_eq (combine_at _ _ _ _ _),
      ZT.toZ_add, ZT.toZ_add, ZT.toZ_eq (reserve_fees R W one m _ _)]
  rw [ZT.toZ_add, ZT.toZ_add]
  exact congrArg₂ (· + ·) eq rfl

theorem aggregate_reserve (W : ZB)
    (h : Γ ⊢[PRAAx] aggregateBounds A a g R M u q p n j v m c N) :
    Γ ⊢[PRAAx] aggregateBounds A a g (reserve R W) M u q p n j v m c N :=
  .andI (reserve_test W h.andE₁) h.andE₂

theorem LiftComparison.aggregate_of_slots (W : LiftComparison) (F H : Evaluation) (U V k w : PTm 2)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (cost : Γ ⊢[PRAAx] scalarFactors (W.withOrders q p).ratios.h (dyadicFamily K J c).arch n
      (W.withOrders q p).ratios.u K (var 0))
    (live : Γ ⊢[PRAAx] regular W.L.factor m W.u)
    (places : Γ ⊢[PRAAx] W.matrices a R v m c N (F.chainSlots U k b W.X W.Y q p m n c))
    (square : Γ ⊢[PRAAx] H.squareSlots V w g l q p j c N) :
    Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J c) a g R W.L.factor W.u q p n j v m c N := by
  have chain := W.chain_of_slots (K := K) (J := J) (q := q) (p := p) F U k cost places
  have base := nonzero_ratProd (W.withOrders q p).ratios.h n (W.withOrders q p).ratios.u (regular_of_scalarFactors cost)
  have restricted := restrict_chains (d := (W.withOrders q p).correction n) live chain
  have localVolume := local_of_chains (d := ((W.withOrders q p).correction n).restrict N) base (regular_family W.L.factor m N W.u)
    restricted
  exact .andI localVolume (H.local_of_slots V w W.ratios K J hq hp square)

#print axioms aggregate_reserve
#print axioms LiftComparison.aggregate_of_slots

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
