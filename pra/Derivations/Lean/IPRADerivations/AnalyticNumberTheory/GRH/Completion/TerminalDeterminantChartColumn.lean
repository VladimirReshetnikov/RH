import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeGamma
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProjectedColumn

/-! # From one projected column price to the powered determinant

Fix the four rates before observing the Gram norm. The signed charges
and the column inequality are then evaluated at the principal price of
that same norm. The rounding terms are covered even for a single column.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open TerminalRateProjectionAllowance (sourceAllowance)
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor zfloor_bounds le_zfloor)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (bound)
open TerminalCorrectedProducer (Input)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (rates)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateExactFees (Arch)
open TerminalRateHeckeBudget (budget gammaRow lift volumeRow)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

def columnArch (s : Inputs) (t B r : PTm 1) (C γ V : ZT 1) : Arch :=
  let x := cutoffCoordinate
  let K := denominator s x t B
  ⟨ZT.ofNat r*(C+ZT.ofNat (K*pw x (num 99))),TerminalRateProjectedColumn.auxiliary s t B,γ,V⟩

def columnWeight (s : Inputs) (L : PTm 1) :=
  levelPower (fullCount s.leftModulus cutoffCoordinate)*fact L

def columnNumerator (s : Inputs) (t B I M L : PTm 1) : ZT 1 :=
  let x := cutoffCoordinate
  let p := level s x t I
  let z := data s x t B p
  let K := denominator s x t B
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let P := logNum M F p
  let R := diagram s x t B I M L
  let O := branch x z.lifts f F P+sourceAllowance f (x*z.base) (logNum M F z.base)
  ZT.ofNat K*(ZT.ofNat (R+E*O)-ZT.ofNat (E*(x*z.base)*totalPlaceCount x*P))

def columnPrice (s : Inputs) (t B I M L : PTm 1) (C : ZT 1) :=
  zle (ZT.ofNat (columnWeight s L)*C) (columnNumerator s t B I M L)

def columnLimit (s : Inputs) (t B I M L : PTm 1) :=
  zfloor (columnNumerator s t B I M L) (columnWeight s L)

theorem column_limit (s : Inputs) (t B I M L : PTm 1)
    (left : s.leftModulus = num 18480) (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) :
    let c := columnLimit s t B I M L
    (Γ ⊢[PRAAx] columnPrice s t B I M L c) ∧
      ∀ y, (Γ ⊢[PRAAx] columnPrice s t B I M L y) → (Γ ⊢[PRAAx] zle y c) := by
  intro c
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have pos := (cofinal_count_bounds s cutoffCoordinate t large src.andE₁ six).andE₁
  have hd : Γ ⊢[PRAAx] le one (columnWeight s L) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two pos) (factorial_positive L)
  exact ⟨(zfloor_bounds _ _ hd).andE₁, fun y h => le_zfloor y _ _ hd h⟩

def chartFees (s : Inputs) (t B I v N M L : PTm 1) (a : Chart) (γ V : ZT 1) :=
  let x := cutoffCoordinate
  let z := data s x t B (level s x t I)
  let D := denominator s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let T := fact z.far*E*fact L
  let P := chartScale a z N D E M L
  let β := budget D T z.lifts z.rank (TerminalAmountReserve.level s x t B)
  let Δ := amount s x t B I M L
  let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) z.rank β Δ
  bound P γ (gammaRow a) (ZT.ofNat (T*z.base)) ⋏
    bound P V (volumeRow a) (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))

theorem chart_of_column_log (s : Inputs) (t B I r U : PTm 1) (f : Input) (C γ V : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one f.field.columnCount)
    (hm : Γ ⊢[PRAAx] le one f.field.degree) (hp : Γ ⊢[PRAAx] le one f.power) :
    let x := cutoffCoordinate
    let z := data s x t B (level s x t I)
    let D := denominator s x t B
    let v := f.field.columnCount
    let a := f.chart r
    let h := a.clearing
    let Q := scalarPower U f.power
    let extra := succ (denominatorOf Q)
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let b := columnArch s t B r C γ V
    (Γ ⊢[PRAAx] chartLogBound U f.power f.field.degree a.auxiliary D b) →
    (Γ ⊢[PRAAx] columnPrice s t B I c.mesh c.horizon C) →
    (Γ ⊢[PRAAx] chartFees s t B I v (count z+extra) c.mesh c.horizon a γ V) →
    (Γ ⊢[PRAAx] nonzero Q ⋏ chartHeightTest s t B I Q r v a) := by
  intro x z D v a h Q extra c b log col fees
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have cov := chart_covolume_of_column s t B I r v (valuationClearing z h) h
    (valuationRow z Q h r) extra C left right sources large div hB hr bounds col
  exact chart_test_of_log s t B I r U f b right sources places hB hv hm hp log cov
    (PolynomialBisection.zle_refl _) fees.andE₁ fees.andE₂

theorem chart_of_column (s : Inputs) (t B I r : PTm 1) (f : Input) (C γ V : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one f.field.columnCount)
    (hm : Γ ⊢[PRAAx] le one f.field.degree) (hp : Γ ⊢[PRAAx] le one f.power)
    (nz : Γ ⊢[PRAAx] nonzero (f.field.q r)) :
    let x := cutoffCoordinate
    let z := data s x t B (level s x t I)
    let D := denominator s x t B
    let v := f.field.columnCount
    let a := f.chart r
    let h := a.clearing
    let Q := scalarPower (f.field.q r) f.power
    let extra := succ (denominatorOf Q)
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let b := columnArch s t B r C γ V
    (Γ ⊢[PRAAx] f.field.norms r (rates b D v)) →
    (Γ ⊢[PRAAx] columnPrice s t B I c.mesh c.horizon C) →
    (Γ ⊢[PRAAx] chartFees s t B I v (count z+extra) c.mesh c.horizon a γ V) →
    (Γ ⊢[PRAAx] nonzero Q ⋏ chartHeightTest s t B I Q r v a) := by
  intro x z D v a h Q extra c b norms col fees
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (TerminalRateClearing.exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
  exact chart_of_column_log s t B I r (f.field.q r) f C γ V left right sources large div hB hr
    bounds hv hm hp (f.field.log_of_norms r f.power D b hm hd nz norms) col fees

#print axioms chart_of_column_log
#print axioms column_limit
#print axioms chart_of_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
