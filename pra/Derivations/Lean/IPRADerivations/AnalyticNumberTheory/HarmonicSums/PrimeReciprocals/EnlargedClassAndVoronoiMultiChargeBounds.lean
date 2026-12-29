import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SignedPrimeCeilingAndMultiModulusBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassNumberHarmonicValuationBounds

/-! # Multi-charge harmonic valuation bounds for enlarged class numbers and Voronoi charges

Combines `SignedPrimeCeilingAndMultiModulusBounds` and `ClassNumberHarmonicValuationBounds`
to prove (in arbitrary `PRAModel`s, arity `1`):
1. `OrderProgram.column_multiCharge_voronoi_eq` — exact `H * G` collapse and decomposition
   on `TerminalGainWeight.column B L` for `P.enlarged.classNumber` and `NewtonUnitMatrix.charge`.
2. `OrderProgram.column_multiCharge_voronoi_le`,
   `OrderProgram.primeLowerWeight_multiCharge_voronoi_le`,
   `OrderProgram.primeWeight_multiCharge_voronoi_le` — unconditional binary-ceiling upper bounds.
3. `OrderProgram.column_multiCharge_voronoi_lower_of_model` — joint class-number +
   `(N + t_hor + 3)^20`-amplified Voronoi term lower bound from pointwise divisibilities.
4. `OrderProgram.column_multiCharge_voronoi_sandwich_of_model` — two-sided sandwich.
5. `TraceOrder.column_multiCharge_voronoi_le` and
   `TraceOrder.column_multiCharge_voronoi_sandwich_of_model` — specializations to
   `traceToOrderProgram A c`.

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds
  (harmonicExponentSum harmonicValSum harmonicValSum_lower_of_primewiseDvd)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (harmonicUpper primeLowerWeight primeWeight)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds
  (column_multiCharge_sum_eq column_multiCharge_sum_le multiChargeValBody
   primeLowerWeight_multiCharge_sum_le primeWeight_multiCharge_sum_le)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term
   chargeValBound charge_pos_and_le_binaryBound)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {D : PRAModel} {pt : D.V}
variable {c₀ c₁ c₂ c₃ c₄ D_def G B L M N e t_hor K₀ K₁ K₃ z_H z_U : PTm 1}
variable {f_H f_U : PTm 2} {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: `OrderProgram.enlarged.classNumber` + `NewtonUnitMatrix.charge`
-- ============================================================================

theorem OrderProgram.column_multiCharge_voronoi_eq
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) :
    (ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
        (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0) ≐
      c₀ * harmonicValSum B (fact L) M D_def +
      (c₁ + c₄) * harmonicValSum B (fact L) M P.enlarged.classNumber +
      c₂ * harmonicValSum B (fact L) M (NewtonUnitMatrix.charge N t_hor) +
      (c₃ + c₄) * harmonicValSum B (fact L) M G) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hH1, hG1] => column_multiCharge_sum_eq hH1 hG1

theorem OrderProgram.column_multiCharge_voronoi_le
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le P.enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
        (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0))
      ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
        harmonicUpper two B L) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hN, hD1, hDb, hH1, hHb, hG1, hGb, hB, hL, h3] => by
    have hU := charge_pos_and_le_binaryBound (t := t_hor) hN
    exact column_multiCharge_sum_le hD1 hDb hH1 hHb hU.andE₁ hU.andE₂ hG1 hGb hB hL h3

theorem OrderProgram.primeLowerWeight_multiCharge_voronoi_le
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le P.enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
        (NewtonUnitMatrix.charge N t_hor) G * primeLowerWeight B L)) M (var 0))
      ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
        harmonicUpper two B L) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hN, hD1, hDb, hH1, hHb, hG1, hGb, hB, hL, h3] => by
    have hU := charge_pos_and_le_binaryBound (t := t_hor) hN
    exact primeLowerWeight_multiCharge_sum_le hD1 hDb hH1 hHb hU.andE₁ hU.andE₂ hG1 hGb hB hL h3

theorem OrderProgram.primeWeight_multiCharge_voronoi_le
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le P.enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
        (NewtonUnitMatrix.charge N t_hor) G * primeWeight B L)) M (var 0))
      ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
        (harmonicUpper two B L + fact L)) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hN, hD1, hDb, hH1, hHb, hG1, hGb, hB, hL, h3] => by
    have hU := charge_pos_and_le_binaryBound (t := t_hor) hN
    exact primeWeight_multiCharge_sum_le hD1 hDb hH1 hHb hU.andE₁ hU.andE₂ hG1 hGb hB hL h3

theorem OrderProgram.column_multiCharge_voronoi_lower_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt) (he : le one e ∈ theory D pt)
    (het : lt e t_hor ∈ theory D pt) (hG1 : le one G ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e) ∈ theory D pt) :
    le ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
        c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U)
      (ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
        (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0)) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have hd_H := primewiseDvd_of_model D pt f_H M z_H P.enlarged.classNumber hpt_H
  have hd_U := primewiseDvd_of_model D pt f_U M z_U (NewtonUnitMatrix.term N e) hpt_U
  exact ipra_fact [hH1, hG1, hN, he, het, hd_H, hd_U] => by
    let Γ₀ : List (Fm PTm 1) :=
      [le one P.enlarged.classNumber, le one G, le (num 6) N, le one e, lt e t_hor,
       WeightedValuationSums.primewiseDvd f_H M z_H P.enlarged.classNumber,
       WeightedValuationSums.primewiseDvd f_U M z_U (NewtonUnitMatrix.term N e)]
    have heq := column_multiCharge_sum_eq (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
      (D_def := D_def) (U := NewtonUnitMatrix.charge N t_hor) (B := B) (L := L) (N := M) hH1 hG1
    have hlow_H := mul_le_mul_left (c₁ + c₄)
      (harmonicValSum_lower_of_primewiseDvd B (fact L) f_H hH1 hd_H)
    have hlow_U := mul_le_mul_left c₂
      (amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term B (fact L) f_U hN he het hd_U)
    have hsum := add_le_add₂ hlow_H hlow_U
    have hle1 : Γ₀ ⊢[PRAAx]
        le ((c₁ + c₄) * harmonicValSum B (fact L) M P.enlarged.classNumber +
            c₂ * harmonicValSum B (fact L) M (NewtonUnitMatrix.charge N t_hor))
           (c₀ * harmonicValSum B (fact L) M D_def +
            (c₁ + c₄) * harmonicValSum B (fact L) M P.enlarged.classNumber +
            c₂ * harmonicValSum B (fact L) M (NewtonUnitMatrix.charge N t_hor) +
            (c₃ + c₄) * harmonicValSum B (fact L) M G) := by
      ipra_le!
    exact le_congr (by ipra_ring) heq.eqSymm (le_trans hsum hle1)

theorem OrderProgram.column_multiCharge_voronoi_sandwich_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt) (he : le one e ∈ theory D pt)
    (het : lt e t_hor ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le P.enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e) ∈ theory D pt) :
    le (B * ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U))
        (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0)) ∈ theory D pt ∧
      le (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0))
        ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
          harmonicUpper two B L) ∈ theory D pt := by
  have hlo := OrderProgram.column_multiCharge_voronoi_lower_of_model
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (B := B) (L := L) ord hN he het hG1 hpt_H hpt_U
  have hup := OrderProgram.column_multiCharge_voronoi_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂)
    (c₃ := c₃) (c₄ := c₄) (t_hor := t_hor) ord hN hD1 hDb hHb hG1 hGb hB hL h3
  exact ⟨ipra_fact [hlo] => mul_le_mul_left B hlo, hup⟩

-- ============================================================================
-- Section 2: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.column_multiCharge_voronoi_le (c : PTm 1)
    (hidx : Supported (theory D pt) (fun Γ => IndexData Γ A c))
    (hN : le (num 6) N ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le (traceToOrderProgram A c).enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
        (traceToOrderProgram A c).enlarged.classNumber
        (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0))
      ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
        harmonicUpper two B L) ∈ theory D pt :=
  OrderProgram.column_multiCharge_voronoi_le (traceToOrderProgram_mem_orderData hidx)
    hN hD1 hDb hHb hG1 hGb hB hL h3

theorem TraceOrder.column_multiCharge_voronoi_sandwich_of_model (c : PTm 1)
    (hidx : Supported (theory D pt) (fun Γ => IndexData Γ A c))
    (hN : le (num 6) N ∈ theory D pt) (he : le one e ∈ theory D pt)
    (het : lt e t_hor ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le (traceToOrderProgram A c).enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e) ∈ theory D pt) :
    le (B * ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U))
        (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
          (traceToOrderProgram A c).enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0)) ∈ theory D pt ∧
      le (B * ap2 (sumF (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
          (traceToOrderProgram A c).enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G * column B L)) M (var 0))
        ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
          harmonicUpper two B L) ∈ theory D pt :=
  OrderProgram.column_multiCharge_voronoi_sandwich_of_model
    (traceToOrderProgram_mem_orderData hidx)
    hN he het hD1 hDb hHb hG1 hGb hB hL h3 hpt_H hpt_U

#print axioms OrderProgram.column_multiCharge_voronoi_eq
#print axioms OrderProgram.column_multiCharge_voronoi_le
#print axioms OrderProgram.primeLowerWeight_multiCharge_voronoi_le
#print axioms OrderProgram.primeWeight_multiCharge_voronoi_le
#print axioms OrderProgram.column_multiCharge_voronoi_lower_of_model
#print axioms OrderProgram.column_multiCharge_voronoi_sandwich_of_model
#print axioms TraceOrder.column_multiCharge_voronoi_le
#print axioms TraceOrder.column_multiCharge_voronoi_sandwich_of_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
