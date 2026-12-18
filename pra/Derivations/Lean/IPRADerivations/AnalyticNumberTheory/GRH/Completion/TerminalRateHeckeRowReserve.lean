import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePaddedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeGamma

/-! # A selectable precision floor for the inverse lift rows

The two signs of a constant reserve in each lift leave the comparison
unchanged. With a nonempty lift family, the joint schedule now sees
at least twice the chosen precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open SignedPrimeHeight (Family Scale LiftComparison)
open SignedPrimePadding (reserve constant padded_size reserve_majorant reserve_matrices size_reserve)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalEmbeddingSource (fees)
open TerminalGainCofinalSource (data)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (size size_add size_neg size_net)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

def ProductData.padRows (A : ProductData) (Z : PTm 1) : ProductData :=
  {A with rows := reserve A.rows (constant Z)}

theorem ProductData.pad_parts (A : ProductData) (Z : PTm 1) {S : Scale}
    {T f m b N r β n J P v : PTm 1}
    (h : Γ ⊢[PRAAx] A.parts.tests S A.cost A.rows T f m b N r β n J P v) :
    let B := A.padRows Z
    Γ ⊢[PRAAx] B.parts.tests S B.cost B.rows T f m b N r β n J P v := by
  intro B
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (reserve_majorant _ h.andE₂.andE₂.andE₂)))

theorem ProductData.pad_matrices (A : ProductData) (Z : PTm 1) {U : LiftComparison}
    {V : ZB} {m v S N : PTm 1} {test : Fm PTm 2}
    (h : Γ ⊢[PRAAx] U.matrices V A.rows v m S N test) :
    Γ ⊢[PRAAx] U.matrices V (A.padRows Z).rows v m S N test :=
  reserve_matrices (constant Z) h

theorem ProductData.pad_table (A : ProductData) (Z v : PTm 1) (o : SourceData)
    {N : PTm 1} (hi : Γ ⊢[PRAAx] lt two N) (hm : Γ ⊢[PRAAx] le one o.lifts) :
    Γ ⊢[PRAAx] le (two*Z) (size ((A.padRows Z).table o v) N (var 0)) := by
  let R := fees (A.padRows Z).rows one o.lifts
  have e := size_net (Γ := Γ) (A.scalar.feeSum A.count) (-R) v N (var 0)
  have l : Γ ⊢[PRAAx] le (size R N (var 0)) (size ((A.padRows Z).table o v) N (var 0)) :=
    le_congr (size_neg R _ _) e.eqSymm (le_add_left _ _)
  exact le_trans (padded_size Z o.lifts A.rows hi hm) l

theorem padded_mesh (s : Inputs) (x t B p D r v Z : PTm 1) (z : Chart)
    (A : ProductData) (G : Family) (j : PTm 1)
    (hK : Γ ⊢[PRAAx] le one (denominator s x t B))
    (degree : Γ ⊢[PRAAx] le one z.degree) (hp : Γ ⊢[PRAAx] le two p) :
    let o := data s x t B p
    let y := jointChart z ((A.padRows Z).table o v) G j
    Γ ⊢[PRAAx] le (two*Z) (schedule s x t B p D r y).mesh := by
  intro o y
  let N := z.extent o
  let W := (A.padRows Z).table o v
  let X := gammaError z G j
  have hi : Γ ⊢[PRAAx] lt two N := le_trans (Common.succ_le_succ hp) (le_add_right _ _)
  have row : Γ ⊢[PRAAx] le (two*Z) (size (W+X) N (var 0)) :=
    le_trans (A.pad_table Z v o hi (pw_one_le Common.one_le_two _))
      (le_congr (.eqRefl _) (size_add W X N _).eqSymm (le_add_right _ _))
  have h : Γ ⊢[PRAAx] le (two*z.degree*size (W+X) N (var 0)) (size (volumeRow y) N (var 0)) := by
    have e := size_reserve (Γ := Γ) z.volume (W+X) z.degree N (var 0)
    rw [at_variable] at e
    exact e
  have paid := (scheduled_mass (Γ := Γ) s x t B p D r y).andE₁
  have budget := mul_le_mul_right (num 10+num 4*size (volumeRow y) N (var 0)) hK
  have positive := mul_le_mul_right (size (W+X) N (var 0)) degree
  refine le_trans (le_trans ?_ budget) paid
  ipra_le! with [row,h,positive]

#print axioms ProductData.pad_parts
#print axioms ProductData.pad_matrices
#print axioms padded_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
