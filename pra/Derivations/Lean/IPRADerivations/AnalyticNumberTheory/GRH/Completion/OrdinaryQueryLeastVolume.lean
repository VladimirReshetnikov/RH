import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryExactVolume

/-! # The exact volume row is no larger at any prime

At an inactive prime the earlier test can omit the gain when the
denominator is a unit and the adjusted charge is nonnegative.
These two conditions give the valuation floor directly. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff mem_neg_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open RationalPrimeValuation (value value_nonnegative_of_integral)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (normColumn normColumn_at)
open TerminalCorrectedGram (Data)
open TerminalDeterminantProduct (atThresholds stackLevelCredit levelThreshold threshold_off threshold_on)
open TerminalEmbeddingCost (amount)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)
open private small_bit from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V}
  (s : SourceData) (P τ d r : PTm 1) (a : Data 1) (G V : ZB) (g v U : PTm 1)
  (B : PTm 2) (p : PTm 1)

theorem multiplier_gain_of_floor (w : ZT 1) (he : Γ ⊢[PRAAx] le one a.degree) :
    let b := (multiplierInput s P τ d a G V g v B).chart r
    (Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (b.clearing*r)*w) - b.combined.val p (var 0))
      (value p (scalarPower U P))) →
    (Γ ⊢[PRAAx] multiplierGain s P τ d r a G V g v U p w) := by
  intro b low
  let h := a.degree*P
  let u := a.auxiliary r
  have price := sum_at (Γ := Γ) s P (τ*d) a.degree u
    (normColumn G g h) (normColumn V v h) p (var 0)
  have left := normColumn_at (Γ := Γ) G g h a.degree p (var 0) (by rw [at_variable]; exact he)
  have right := normColumn_at (Γ := Γ) V v h a.degree p (var 0) (by rw [at_variable]; exact he)
  simp only [at_variable] at price left right
  change Γ ⊢[PRAAx] ZT.eq (b.combined.val p (var 0)) _ at price
  change Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (h*r)*w) - b.combined.val p (var 0))
    (value p (scalarPower U P)) at low
  unfold multiplierGain multiplierTarget
  ipra_zle [h,u,amount] zsl low with -ZT.toZ_eq price -
    𝔞 u*ZT.toZ_eq left - ZT.toZ_eq right

private theorem floor_of_level_credit (h : PTm 1) (X Y : ZT 1)
    (paid : Γ ⊢[PRAAx] zle (-Y) (X+ZT.ofNat (stackLevelCredit s h r p))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (h*r)*levelThreshold s p) - X) Y := by
  ipra_zle [levelThreshold,stackLevelCredit] zsl paid

theorem exact_volume_le (he : le one a.degree ∈ theory M x) (hp : prime p ∈ theory M x) :
    let b := (multiplierInput s P τ d a G V g v B).chart r
    let Q := scalarPower U P
    atThresholds s Q b.clearing r p b.combined (theory M x)
      (fun w => multiplierGain s P τ d r a G V g v U p w ∈ theory M x) →
    zle ((exactVolume s P τ d r a G g v U).val p (var 0)) (V.val p (var 0)) ∈ theory M x := by
  intro b Q tests
  have signs : ((smallNonsplit s.twist p s.far ≐ zero) ⋎
      (smallNonsplit s.twist p s.far ≐ one)) ∈ theory M x := by
    ipra_derive []
    exact small_bit _ _ _
  rcases mem_or_iff.mp signs with off | on
  · have low : multiplierGain s P τ d r a G V g v U p (levelThreshold s p) ∈ theory M x := by
      by_cases den : dvd p (denominatorOf Q) ∈ theory M x
      · exact tests.2 off (.inl den)
      by_cases good : zle (ZT.ofNat zero)
          (b.combined.val p (var 0) + ZT.ofNat (stackLevelCredit s b.clearing r p)) ∈ theory M x
      · have clean : neg (dvd p (denominatorOf Q)) ∈ theory M x := mem_neg_iff.mpr den
        ipra_derive [he,hp,good,clean]
        have lower := value_nonnegative_of_integral (q := Q) hp clean
        refine multiplier_gain_of_floor s P τ d r a G V g v U B p _ he ?_
        refine floor_of_level_credit s r p b.clearing (b.combined.val p (var 0)) (value p Q) ?_
        ipra_zle zsl good + zsl lower
      · exact tests.2 off (.inr good)
    ipra_derive [off,low]
    exact (volume_gain_iff s P τ d r a G g v U V p _ (threshold_off s p off)).mp low
  · ipra_derive [on,low := tests.1 on]
    exact (volume_gain_iff s P τ d r a G g v U V p _ (threshold_on s p on)).mp low

#print axioms multiplier_gain_of_floor
#print axioms exact_volume_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
