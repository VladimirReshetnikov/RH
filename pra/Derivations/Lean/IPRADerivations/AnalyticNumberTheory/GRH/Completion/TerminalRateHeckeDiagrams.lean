import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFinitePartSupport
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFiniteCorrection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeReservedSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeGamma

/-! # Volume and auxiliary height on one reserved chart

Use normalized real reference values for both ratios. The real cost
of the two products is supplied directly by the prices of the factors.
One mesh pays the two finite differences. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalFinitePart (family factors_of_integral integral_family)
open LeanProofs.IPRA.Analysis.RationalProductValues (regular)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalLiftCompression (Lift)
open RationalLogarithmRate (scalarFactors regular_of_scalarFactors)
open RationalPrimeValuation (integralFactors)
open SignedPrimeHeight (Family LiftComparison SquareRatios chainTests squareRow)
open TerminalDeterminantProduct (localBounds)
open TerminalJoinNearBound (loss)
open TerminalRateExactFees (Arch)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedPrimeHeight (indexed)
open TerminalRateAccount (schedule)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

theorem reserve_volume_bounds (z : Chart) (W : ZB) {R : ZB} {q N : PTm 1}
    (h : Γ ⊢[PRAAx] localBounds (volumeRow z) R q z.clearing N (var 0)) :
    Γ ⊢[PRAAx] localBounds (volumeRow (reserveChart z W)) R q z.clearing N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp]
  exact PolynomialBisection.zle_congr
    (ZT.toZ_eq (SignedPrimePadding.reserve_fees z.volume W one z.degree _ _)).symm rfl
    ((h.allOpen.wk.wk.impE hi).impE hp)

theorem joint_of_weighted (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (U : SignedPrimeHeight.ChainRatios) (M : PTm 2) (u : PTm 1)
    (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (norm : Γ ⊢[PRAAx] zle a.volume (ZT.ofNat zero) ⋏ zle a.gamma (ZT.ofNat zero)) :
    let p := level s x t D
    let o := data s x t B p
    let W := A.table o v
    let y := jointChart z W G j
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] A.weighted s x t B D r v y) →
    (Γ ⊢[PRAAx] scalarFactors U.h A.scalar.arch A.count U.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.h A.count U.u (z.extent o)) →
    (Γ ⊢[PRAAx] scalarFactors (family M) A.cost o.lifts (pairT (z.extent o) u) K (var 0)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W
      (RationalChainVolume.multiplier (family M) (U.base A.count) v o.lifts (pairT (z.extent o) u))
      z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] ramified V G j o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (gammaRow z) (squareRow G j) (g.multiplier j)
      z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B))) ⋏
      zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro p o W y c K E T V k Δ b scalar lifted cost tail lift places
    rows real support tests
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG high hB).andE₁
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have count := cofinal_count_bounds s x t high srcF.andE₁ six
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two count.andE₁
  have mass := (joint_mass s x t B p D r v E z W G j hd degree power hv).andE₁
  refine .andI ?_ (gamma_of_local s x t B p D r E z a W G j g right srcF srcG high hB
    hE degree power norm.andE₂ rows real support tests)
  have localVolume := reserve_volume_bounds z (W+gammaError z G j) places
  refine volume_of_weighted s x t B D r v y A a
    (RationalChainVolume.multiplier (family M) (U.base A.count) v o.lifts (pairT (z.extent o) u))
    (ZT.ofNat v*A.scalar.archSum A.count + A.cost.sum o.lifts (var 0)) right srcF srcG high hB
    hv degree power scalar lifted ?_ (RationalChainVolume.under_multiplier v hd (U.real (A := A.scalar) hd cost) lift)
    (RationalPrimeValuation.nonnegativeTail_product v (U.tail tail) (integral_family M o.lifts (z.extent o) u))
    localVolume mass
  unfold ProductData.arch
  ipra_zle zsl norm.andE₁

theorem joint_of_bounds (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (U : SignedPrimeHeight.ChainRatios) (M : PTm 2) (u : PTm 1)
    (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (norm : Γ ⊢[PRAAx] zle a.volume (ZT.ofNat zero) ⋏ zle a.gamma (ZT.ofNat zero)) :
    let p := level s x t D
    let o := data s x t B p
    let W := A.table o v
    let y := jointChart z W G j
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let P := E*allUnits o (column c.mesh c.horizon) o.far (var 0)
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (indexed Γ o.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] scalarFactors U.h A.scalar.arch A.count U.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.h A.count U.u (z.extent o)) →
    (Γ ⊢[PRAAx] scalarFactors (family M) A.cost o.lifts (pairT (z.extent o) u) K (var 0)) →
    (Γ ⊢[PRAAx] localBounds (volumeRow z) W
      (RationalChainVolume.multiplier (family M) (U.base A.count) v o.lifts (pairT (z.extent o) u))
      z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] ramified V G j o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (gammaRow z) (squareRow G j) (g.multiplier j)
      z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B))) ⋏
      zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro p o W y c K E T V k n β J P Δ b scalar lifted cost tail lift places
    rows real support tests
  have paid := weighted_of_parts s x t B D r v y A left right srcF srcG large div hB bounds lifted
  exact joint_of_weighted s x t B D r v z A a U M u G j g left right srcF srcG large hB
    hv degree power norm scalar paid cost tail lift places rows real support tests

theorem joint_of_local (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (U : LiftComparison)
    (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (norm : Γ ⊢[PRAAx] zle a.volume (ZT.ofNat zero) ⋏ zle a.gamma (ZT.ofNat zero)) :
    let p := level s x t D
    let o := data s x t B p
    let W := A.table o v
    let y := jointChart z W G j
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let P := E*allUnits o (column c.mesh c.horizon) o.far (var 0)
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (indexed Γ o.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] scalarFactors U.ratios.h A.scalar.arch A.count U.ratios.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.ratios.h A.count U.ratios.u (z.extent o)) →
    (Γ ⊢[PRAAx] scalarFactors (family U.L.factor) A.cost o.lifts (pairT (z.extent o) U.u) K (var 0)) →
    (Γ ⊢[PRAAx] regular U.L.factor o.lifts U.u) →
    (Γ ⊢[PRAAx] chainTests (U.X.chain o.lifts) (U.Y.chain o.lifts) (U.correction A.count)
      (volumeRow z) A.rows (A.scalar.feeSum A.count) v o.lifts z.clearing (z.extent o)) →
    (Γ ⊢[PRAAx] ramified V G j o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u (z.extent o)) →
    (Γ ⊢[PRAAx] localBounds (gammaRow z) (squareRow G j) (g.multiplier j)
      z.clearing (z.extent o) (var 0)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B))) ⋏
      zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro p o W y c K E T V k n β J P Δ b scalar lifted cost tail lift live places
    rows real support tests
  have base := RationalLiftChainExchange.nonzero_ratProd U.ratios.h A.count U.ratios.u (regular_of_scalarFactors cost)
  have restricted := SignedPrimeHeight.restrict_chains (d := U.correction A.count) live places
  have localVolume := SignedPrimeHeight.local_of_chains (d := (U.correction A.count).restrict (z.extent o)) base (regular_of_scalarFactors lift)
    restricted
  exact joint_of_bounds s x t B D r v z A a U.ratios U.L.factor U.u G j g
    left right srcF srcG large div hB bounds hv degree power norm scalar lifted cost tail
    lift localVolume rows real support tests

theorem joint_of_diagrams (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (a : Arch) (U : LiftComparison) (C Q : PTm 2) (l : ZT 2)
    (Z : PTm 2) (u w : ZB) (G : Family) (j : PTm 1) (g : SquareRatios)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (hv : Γ ⊢[PRAAx] le one v) (degree : Γ ⊢[PRAAx] le one z.degree)
    (power : Γ ⊢[PRAAx] le one z.power)
    (norm : Γ ⊢[PRAAx] zle a.volume (ZT.ofNat zero) ⋏ zle a.gamma (ZT.ofNat zero)) :
    let p := level s x t D
    let o := data s x t B p
    let W := A.table o v
    let y := jointChart z W G j
    let c := schedule s x t B p D r y
    let K := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact o.far*E*fact c.horizon
    let V := scale o z K E c.mesh c.horizon
    let k := o.rank
    let n := quo k two
    let β := budget K T o.lifts k (TerminalAmountReserve.level s x t B)
    let J := fact o.far*jets s x t B D c.mesh c.horizon
    let P := E*allUnits o (column c.mesh c.horizon) o.far (var 0)
    let Δ := amount s x t B D c.mesh c.horizon
    let b := TerminalRateExactFees.budget a y o K c.mesh c.horizon
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (indexed Γ o.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] scalarFactors U.ratios.h A.scalar.arch A.count U.ratios.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors U.ratios.h A.count U.ratios.u (z.extent o)) →
    (Γ ⊢[PRAAx] U.L.energies Z u w A.cost o.lifts U.u K (var 0)) →
    (Γ ⊢[PRAAx] U.L.tailTests o.lifts U.u (z.extent o)) →
    (Γ ⊢[PRAAx] U.matrices (volumeRow z) A.rows v o.lifts z.clearing (z.extent o)
      (U.ratios.norms U.X U.Y A.scalar C Q l o.lifts A.count z.clearing)) →
    (Γ ⊢[PRAAx] ramified V G j o.lifts (auxiliaryRank x) o.far T) →
    (Γ ⊢[PRAAx] scalarFactors g.h G.arch j g.u K (var 0)) →
    (Γ ⊢[PRAAx] integralFactors g.h j g.u (z.extent o)) →
    (Γ ⊢[PRAAx] g.tests G (gammaRow z) j z.clearing (z.extent o)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat T*b.volume+ZT.ofNat (K*v*o.lifts*k*Δ))
      (ZT.ofNat (T*v*(TerminalAmountReserve.level s x t B+loss s x t B))) ⋏
      zle b.gamma (ZT.ofNat (TerminalAmountReserve.level s x t B))) := by
  intro p o W y c K E T V k n β J P Δ b scalar lifted cost tail energy integral places
    rows real support tests
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (TerminalRateClearing.exact_scale s x t B srcF srcG high hB).andE₁
  have realLift := Lift.scalarFactors_of_energy hd energy
  exact joint_of_local s x t B D r v z A a U G j g left right srcF srcG large div hB
    bounds hv degree power norm scalar lifted cost tail
    (factors_of_integral realLift (Lift.integralFactors_of_energy energy integral))
    (regular_of_scalarFactors realLift)
    (U.chain_of_norms cost places) rows real support
    (g.local_bounds (regular_of_scalarFactors real) tests)

#print axioms joint_of_weighted
#print axioms joint_of_bounds
#print axioms joint_of_local
#print axioms joint_of_diagrams

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
