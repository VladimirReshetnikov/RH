import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainLogarithm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartHeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeGamma
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftComparison

/-! # The two signed heights on the principal mesh

The two correction factors use the same prime range as the powered norm.
Supply the real price and the integral tail on the factors themselves.
For matrix comparisons both follow from the lift energies and tail tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open RationalLiftCompression (Lift)
open RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open RationalPrimeValuation (integralFactors nonnegativeTail_product)
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (Family LiftComparison SquareRatios bound chainTests indexed squareRow
  transferMesh local_of_chains)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalCorrectedPrice (demandAt)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalGainWeight (column)
open TerminalJoinNearBound (baseLogDen)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirection (amount jets)
open TerminalRateExactFees (Arch)
open TerminalRateHeckeBudget (ProductData budget gammaRow gamma_bound_of_local lift ramified
  scalar_size scheduled_lifts_at volumeRow volume_bound_of_weighted weighted_of_factors)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

/-- Each correction row can be bounded after summing over the places above a prime.
Only the two rational multipliers and their prices need to be shared. -/
theorem chart_fees_of_local_bounds (s : Inputs) (t B I Q r v : PTm 1) (a : Chart) (b : Arch)
    (A : ProductData) (U : LiftComparison)
    (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (norm : Γ ⊢[PRAAx] zle b.volume (ZT.ofNat zero) ⋏ zle b.gamma (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let h := a.clearing
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let V := chartScale a z N D E M L
    let k := z.rank
    let β := budget D T z.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let P := E*allUnits z (column M L) z.far (var 0)
    let Δ := amount s x t B I M L
    let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) k β Δ
    (Γ ⊢[PRAAx] ramified V A.scalar A.count z.lifts (auxiliaryRank x) z.far T) →
    (indexed Γ z.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T z.placeCount z.lifts z.base z.far
      (auxiliaryRank x) β (quo k two) J P v) →
    (Γ ⊢[PRAAx] scalarFactors U.ratios.h A.scalar.arch A.count U.ratios.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.ratios.h A.count U.ratios.u N) →
    (Γ ⊢[PRAAx] scalarFactors U.L.factor A.cost z.lifts U.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.L.factor z.lifts U.u N) →
    (Γ ⊢[PRAAx] localBounds (volumeRow a) (A.table z v) ((U.correction A.count).q v z.lifts)
      h N (var 0)) →
    (Γ ⊢[PRAAx] transferMesh V (volumeRow a) (A.table z v) ((U.correction A.count).q v z.lifts)
      M v (T*v)) →
    (Γ ⊢[PRAAx] ramified V G j z.lifts (auxiliaryRank x) z.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u N) →
    (Γ ⊢[PRAAx] localBounds (gammaRow a) (squareRow G j) (g.multiplier j) h N (var 0)) →
    (Γ ⊢[PRAAx] transferMesh V (gammaRow a) (squareRow G j) (g.multiplier j) M one T) →
    (Γ ⊢[PRAAx] bound V b.gamma (gammaRow a) (ZT.ofNat (T*z.base)) ⋏
      bound V b.volume (volumeRow a) (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) := by
  intro x p z D h extra N c M L E T V k β J P Δ H scalar parts cost tail factors integral
    localVolume volumeMesh rows real support tests gammaMesh
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ high hB).andE₁
  let F := valuationClearing z h
  let R := copies (correction z F r (valuationRow z Q h r)) (factor s t*baseLogDen s x t B*h)
  let demand := demandAt z R (rank s t B (clearing z F*h*r)) one D N
  have clocks := TerminalGainArchSharedClock.paid s x t I (succ demand) N sources.andE₁ sources.andE₂ high
  have hm : Γ ⊢[PRAAx] le one M :=
    le_trans (Common.one_le_succ demand) clocks.andE₂.andE₂.andE₁
  have hl : Γ ⊢[PRAAx] le (M*N) L := clocks.andE₂.andE₂.andE₂
  have size := scalar_size s x t B p sources.andE₁ sources.andE₂ high hB
  have geometry := TerminalGainArchRowReserve.geometry s x t B p sources.andE₁ sources.andE₂ high hB
  have hb : Γ ⊢[PRAAx] le two z.base := le_trans (le_base_pw (Common.one_le_succ (num 33)))
    geometry.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  refine .andI (gamma_bound_of_local V M L G j g (gammaRow a) b.gamma rfl rfl hd hm hl size hb
    norm.andE₂ rows real support tests gammaMesh) ?_
  have lifted := weighted_of_factors (scheduled_lifts_at s x t B I M L V rfl A.parts v A.cost A.rows
    left right sources.andE₁ sources.andE₂ large div hB bounds clocks.andE₁ clocks.andE₂.andE₁ parts)
  have base := U.ratios.real (A := A.scalar) hd cost
  have arch := RationalChainVolume.under_multiplier v hd base factors
  have late := nonnegativeTail_product v (U.ratios.tail tail) integral
  refine volume_bound_of_weighted z V M L v A (volumeRow a) b.volume H rfl rfl hd hm hl
    size scalar lifted ?_ arch late localVolume volumeMesh
  unfold ProductData.arch
  ipra_zle zsl norm.andE₁

/-- Both matrix diagrams and algebraic slots give these chain and square comparisons. -/
theorem chart_fees_of_comparisons (s : Inputs) (t B I Q r v : PTm 1) (a : Chart) (b : Arch)
    (A : ProductData) (U : LiftComparison) (Z : PTm 2) (u w : ZB)
    (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (norm : Γ ⊢[PRAAx] zle b.volume (ZT.ofNat zero) ⋏ zle b.gamma (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let h := a.clearing
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let V := chartScale a z N D E M L
    let k := z.rank
    let β := budget D T z.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let P := E*allUnits z (column M L) z.far (var 0)
    let Δ := amount s x t B I M L
    let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) k β Δ
    (Γ ⊢[PRAAx] ramified V A.scalar A.count z.lifts (auxiliaryRank x) z.far T) →
    (indexed Γ z.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T z.placeCount z.lifts z.base z.far
      (auxiliaryRank x) β (quo k two) J P v) →
    (Γ ⊢[PRAAx] scalarFactors U.ratios.h A.scalar.arch A.count U.ratios.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.ratios.h A.count U.ratios.u N) →
    (Γ ⊢[PRAAx] U.L.energies Z u w A.cost z.lifts U.u D (var 0)) →
    (Γ ⊢[PRAAx] U.L.tailTests z.lifts U.u N) →
    (Γ ⊢[PRAAx] chainTests (U.X.chain z.lifts) (U.Y.chain z.lifts) (U.correction A.count)
      (volumeRow a) A.rows (A.scalar.feeSum A.count) v z.lifts h N) →
    (Γ ⊢[PRAAx] transferMesh V (volumeRow a) (A.table z v) ((U.correction A.count).q v z.lifts)
      M v (T*v)) →
    (Γ ⊢[PRAAx] ramified V G j z.lifts (auxiliaryRank x) z.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u N) →
    (Γ ⊢[PRAAx] localBounds (gammaRow a) (squareRow G j) (g.multiplier j) h N (var 0)) →
    (Γ ⊢[PRAAx] transferMesh V (gammaRow a) (squareRow G j) (g.multiplier j) M one T) →
    (Γ ⊢[PRAAx] bound V b.gamma (gammaRow a) (ZT.ofNat (T*z.base)) ⋏
      bound V b.volume (volumeRow a) (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) := by
  intro x p z D h extra N c M L E T V k β J P Δ H scalar parts cost tail energy integral
    chain volumeMesh rows real support tests gammaMesh
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ high hB).andE₁
  have base := U.ratios.real (A := A.scalar) hd cost
  have factors := Lift.scalarFactors_of_energy hd energy
  have localVolume := local_of_chains (d := U.correction A.count) base.andE₁.andE₁
    (regular_of_scalarFactors factors) chain
  exact chart_fees_of_local_bounds s t B I Q r v a b A U G j g left right sources large div hB
    bounds norm scalar parts cost tail factors (Lift.integralFactors_of_energy energy integral)
    localVolume volumeMesh rows real support tests gammaMesh

theorem chart_fees_of_diagrams (s : Inputs) (t B I Q r v : PTm 1) (a : Chart) (b : Arch)
    (A : ProductData) (U : LiftComparison) (C Y : PTm 2) (l : ZT 2) (Z : PTm 2) (u w : ZB)
    (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (norm : Γ ⊢[PRAAx] zle b.volume (ZT.ofNat zero) ⋏ zle b.gamma (ZT.ofNat zero)) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let h := a.clearing
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let V := chartScale a z N D E M L
    let k := z.rank
    let β := budget D T z.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact z.far*jets s x t B I M L
    let P := E*allUnits z (column M L) z.far (var 0)
    let Δ := amount s x t B I M L
    let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) k β Δ
    (Γ ⊢[PRAAx] ramified V A.scalar A.count z.lifts (auxiliaryRank x) z.far T) →
    (indexed Γ z.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T z.placeCount z.lifts z.base z.far
      (auxiliaryRank x) β (quo k two) J P v) →
    (Γ ⊢[PRAAx] scalarFactors U.ratios.h A.scalar.arch A.count U.ratios.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.ratios.h A.count U.ratios.u N) →
    (Γ ⊢[PRAAx] U.L.energies Z u w A.cost z.lifts U.u D (var 0)) →
    (Γ ⊢[PRAAx] U.L.tailTests z.lifts U.u N) →
    (Γ ⊢[PRAAx] U.matrices (volumeRow a) A.rows v z.lifts h N
      (U.ratios.norms U.X U.Y A.scalar C Y l z.lifts A.count h)) →
    (Γ ⊢[PRAAx] transferMesh V (volumeRow a) (A.table z v) ((U.correction A.count).q v z.lifts)
      M v (T*v)) →
    (Γ ⊢[PRAAx] ramified V G j z.lifts (auxiliaryRank x) z.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u D (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u N) →
    (Γ ⊢[PRAAx] g.tests G (gammaRow a) j h N) →
    (Γ ⊢[PRAAx] transferMesh V (gammaRow a) (squareRow G j) (g.multiplier j) M one T) →
    (Γ ⊢[PRAAx] bound V b.gamma (gammaRow a) (ZT.ofNat (T*z.base)) ⋏
      bound V b.volume (volumeRow a) (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) := by
  intro x p z D h extra N c M L E T V k β J P Δ H scalar parts cost tail energy integral
    diagrams volumeMesh rows real support tests gammaMesh
  exact chart_fees_of_comparisons s t B I Q r v a b A U Z u w G j g left right sources large div hB
    bounds norm scalar parts cost tail energy integral (U.chain_of_norms (A := A.scalar) cost diagrams)
    volumeMesh rows real support (g.local_bounds (regular_of_scalarFactors real) tests) gammaMesh

#print axioms chart_fees_of_local_bounds
#print axioms chart_fees_of_comparisons
#print axioms chart_fees_of_diagrams

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
