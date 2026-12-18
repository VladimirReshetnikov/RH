import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicCeiling
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexDiagramSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSupplement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateColumnReserve

/-! # Pay for the supplemental columns from the source dimensions

Bound the row count by a power of two. Its exponent times the box
height per colour suffices to check the cost of the entire supplement.
The comparison uses no root samples or chosen basis vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE)
open SpreadColumnBasis (boxes_le retained_cell_count)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLatticeSample (shortPrice)
open TerminalLongFormBudget (rankFactor)
open TerminalRateBudget (refinement scale raw scale_positive)
open TerminalRateClearing (denominator)
open TerminalRateMargin (cap)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def supplementRoom (W : PTm 1) :=
  let x := cutoffCoordinate
  let o := data S x t w.M (level S x t D)
  le w.src.rows (pw two W) ⋏ le (W*w.src.box) (x*(o.far*o.base)*(o.far*o.base))

theorem supplement_price (W k : PTm 1)
    (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (room : Γ ⊢[PRAAx] w.supplementRoom S t D W) :
    let K := denominator S cutoffCoordinate t w.M
    let a := w.src
    Γ ⊢[PRAAx] rationalLE (shortPrice a.shape a.rows a.cell)
      (cap (scale K k) (raw k (shortAllowance S t w.M D))) := by
  intro K a
  let x := cutoffCoordinate
  let p := level S x t D
  let o := data S x t w.M p
  have hM := orbit.andE₁.andE₁
  have hd := (TerminalRateClearing.exact_scale S x t w.M sources.andE₁ sources.andE₂ large hM).andE₁
  have paid := TerminalRateColumnReserve.cofinal S x t w.M p right sources.andE₁ sources.andE₂ large hM
  have h := orbit.andE₂.andE₁
  unfold sourceShape at h
  ipra_rcases h as ⟨cell,entry,_,_,_,_,boxes⟩
  have deg := boxes_le boxes
  have lim := retained_cell_count a.shape a.rows a.cell cell entry
  refine RationalLogarithmRate.cube_power_ceiling (scale_positive K k hd) room.andE₁ lim ?_
  let f := o.placeCount
  let B := o.base
  let N := o.far
  let J := refinement k
  unfold scale raw shortAllowance rankFactor
  ipra_zle 𝔞 (K*J*num 3*W) * sl deg + 𝔞 (K*J*num 3*f) * sl room.andE₂ +
    𝔞 (J*two*(N*N)*B) * sl paid + 𝔞 (num 197*K*J*f*x*N*N*B*B)

/-- A source of size at most the weight base can use up to the far
cutoff times the long order in each colour. -/
theorem supplement_of_shape (k : PTm 1)
    (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D) :
    let x := cutoffCoordinate
    let o := data S x t w.M (level S x t D)
    let K := denominator S x t w.M
    let a := w.src
    (Γ ⊢[PRAAx] le o.placeCount o.base) →
    (Γ ⊢[PRAAx] le a.size o.base) →
    (Γ ⊢[PRAAx] le a.box (o.far*(x*o.base))) →
    (Γ ⊢[PRAAx] rationalLE (shortPrice a.shape a.rows a.cell)
      (cap (scale K k) (raw k (shortAllowance S t w.M D)))) := by
  intro x o K a places size box
  have far : Γ ⊢[PRAAx] le two o.far :=
    (SpreadWeightLogNear.far_cutoff_guards S x t sources.andE₁ sources.andE₂ large).andE₁
  have rows : Γ ⊢[PRAAx] le a.rows (o.placeCount*a.size) :=
    orbit.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have bits : Γ ⊢[PRAAx] le o.base (pw two o.base) :=
    le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _)
  apply w.supplement_price S t D (o.base+o.base) k right sources large orbit
  refine .andI (le_trans rows (le_congr (.eqRefl _) (pw_add _ _ _).eqSymm
    (Common.mul_le_mul (le_trans places bits) (le_trans size bits)))) ?_
  ipra_le 𝔞 (o.base+o.base) * sl box + 𝔞 (x*o.far*o.base*o.base) * sl far

#print axioms supplement_price
#print axioms supplement_of_shape

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
