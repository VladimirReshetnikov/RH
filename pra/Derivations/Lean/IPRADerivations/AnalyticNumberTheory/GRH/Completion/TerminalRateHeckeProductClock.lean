import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeVolumeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBareMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeUniformInputs

/-! # A single logarithm comparison for the uniform volume stack

The signed product depends on the volume ratio at each prime but has
no free correction factors. The bound contains the full positive
prime-sum contribution in the direction amount. The transfer costs
one unit before dividing by the clearing power. The ordinary schedule
already funds this comparison, with no extra precision reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (volumeExponent productQuote volume_product)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)

variable {Γ : List (Fm PTm 1)}

def productClock (s : Inputs) (t B D v : PTm 1) (z : Chart) (M L : PTm 1)
    (V : PTm 2) (q p n : PTm 1) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact o.far*E*fact L
  let β := budget K T o.lifts o.rank (TerminalAmountReserve.level s x t B)
  let Δ := amount s x t B D M L
  let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) o.rank β Δ
  let N := z.extent o
  let e := volumeExponent V q p n v o.lifts z.degree N
  productQuote e N T z.clearing (ZT.ofNat v*(ZT.ofNat o.lifts*h-ZT.ofNat T))

theorem weighted_of_product (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (V : PTm 2) (q p n j u extra : PTm 1)
    (hk : Γ ⊢[PRAAx] le one (denominator s cutoffCoordinate t B))
    (hd : Γ ⊢[PRAAx] le one z.degree)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate)) :
    let x := cutoffCoordinate
    let l := level s x t D
    let o := data s x t B l
    let K := denominator s x t B
    let N := z.extent o
    let d := uniform V scalarOne u q p n j v o.lifts z.degree N
    let I := d.bareAt N K extra
    let y := reserveChart z (d.models.extra s t B o z v I)
    let c := schedule s x t B l D r y
    (Γ ⊢[PRAAx] productClock s t B D v z c.mesh c.horizon V q p n) →
    (Γ ⊢[PRAAx] d.weightedClock s t B D v z c.mesh c.horizon N) := by
  intro x l o K N d I y c test
  have mesh := d.models.rows_mesh s t B D r v z I hk hd
  let S := scale o z K (levelPower (fullCount s.leftModulus x)) c.mesh c.horizon
  have high : Γ ⊢[PRAAx] le one (S.U*S.F) :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (factorial_positive o.far)
        (Common.one_le_mul _ _ Common.one_le_two hf)) (factorial_positive c.horizon)
  exact volume_product (s := S) (M := c.mesh) (L := c.horizon) V u q p n v o.lifts z.degree
    rfl rfl high mesh.andE₁ mesh.andE₂.andE₁ mesh.andE₂.andE₂ test

#print axioms weighted_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs
