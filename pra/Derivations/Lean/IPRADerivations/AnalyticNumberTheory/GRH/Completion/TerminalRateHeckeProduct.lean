import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalars
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeIndexed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCofinal

/-! # The price before a single change of multiplier

Accumulate all lift contributions on the scheduled mesh. The cost of
the scalar product is paid with the target dimension as exponent.
The resulting price leaves one height unit per target dimension
for the transfer from the computed table to the original chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open SignedPrimeHeight (Family bound indexed family combine product)
open TerminalEmbeddingSource (fees)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateAccount (demand schedule)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalDeterminantProduct (primeMajorant)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets)

variable {Γ : List (Fm PTm 1)}

structure ProductData where
  scalar : Family
  count : PTm 1
  parts : Parts
  cost : ZB
  rows : ZB

def ProductData.arch (A : ProductData) (o : SourceData) (v : PTm 1) :=
  A.cost.sum o.lifts (var 0)+ZT.ofNat v*A.scalar.archSum A.count

def ProductData.table (A : ProductData) (o : SourceData) (v : PTm 1) :=
  combine (fees A.rows one o.lifts) (A.scalar.feeSum A.count) v

def target (o : SourceData) (T v : PTm 1) (h : ZT 1) :=
  ZT.ofNat v*(ZT.ofNat (T*o.base)+ZT.ofNat o.lifts*h)

private theorem accumulate {V : SignedPrimeHeight.Scale} {o : SourceData} {A : ProductData}
    {T v η : PTm 1} {h d : ZT 1}
    (spare : Γ ⊢[PRAAx] le T (o.lifts*η))
    (first : Γ ⊢[PRAAx] bound V (A.scalar.archSum A.count) (A.scalar.feeSum A.count)
      (ZT.ofNat (T*o.base)))
    (rest : Γ ⊢[PRAAx] SignedPrimeHeight.factors V o.lifts A.cost A.rows one
      (ZT.ofNat v*(h-ZT.ofNat η)))
    (real : Γ ⊢[PRAAx] zle d (A.arch o v)) :
    Γ ⊢[PRAAx] bound V d (A.table o v) (target o T v h-ZT.ofNat (T*v)) := by
  have price := product v (family _ _ _ _ _ _ rest) first
  unfold ProductData.arch at real
  unfold ProductData.table target
  unfold bound at price ⊢
  ipra_zle zsl price + 𝔞 (V.U*V.F*V.c)*zsl real + 𝔞 (V.K*V.c*v)*sl spare

theorem product_price (s : Inputs) (x t B D r v : PTm 1) (z : Chart)
    (A : ProductData) (d : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x)) :
    let p := level s x t D
    let o := data s x t B p
    let c := schedule s x t B p D r z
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
    let h := lift T o.placeCount o.lifts o.base o.far (auxiliaryRank x) k β Δ
    (Γ ⊢[PRAAx] ramified V A.scalar A.count o.lifts (auxiliaryRank x) o.far T) →
    (indexed Γ o.lifts ⊢[PRAAx] A.parts.tests V A.cost A.rows T o.placeCount o.lifts o.base o.far
      (auxiliaryRank x) β n J P v) →
    (Γ ⊢[PRAAx] zle d (A.arch o v)) →
    (Γ ⊢[PRAAx] bound V d (A.table o v) (target o T v h-ZT.ofNat (T*v))) := by
  intro p o c K E T V k n β J P Δ h pairCosts lifted real
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clocks := TerminalGainArchSharedClock.paid s x t D (succ (demand z o r K)) (z.extent o)
    srcF srcG places
  have first := (scalar_prices (scalar_size s x t B p srcF srcG places hB) pairCosts).andE₁
  have rest := scheduled_lifts s x t B D c.mesh c.horizon z A.parts v A.cost A.rows
    left right srcF srcG large div hB bounds clocks.andE₁ clocks.andE₂.andE₁ lifted
  exact accumulate (A := A) (o := o) (V := V) (h := h) (v := v) rest.andE₁ first rest.andE₂ real

#print axioms product_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
