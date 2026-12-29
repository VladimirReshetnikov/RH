import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankSignedPrimeOrderBudget
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EnlargedClassAndVoronoiMultiChargeBounds

/-! # General-rank `(r, v)` signed prime-order budgets for enlarged class numbers and Voronoi charges

Instantiates `GeneralRankSignedPrimeOrderBudget` on `OrderProgram.enlarged.classNumber` (and
`traceToOrderProgram A c`) paired with `NewtonUnitMatrix.charge N t_hor` in arbitrary `PRAModel`s:
1. `OrderProgram.sourceDiscount_voronoi_eq` and `OrderProgram.retainedDiscount_voronoi_eq` —
   exact `H * G` collapse on `TerminalGainWeight.column B L`.
2. `OrderProgram.retainedDiscount_voronoi_lower_of_model` — joint enlarged class-number and
   `(N + t_hor + 3)^20`-amplified Voronoi term lower bound on `retainedDiscountGeneral`.
3. `OrderProgram.netOrderBudget_voronoi_upper_of_model` — explicit signed upper bound on
   `orderTotalGeneral` retaining the amplified Voronoi and class-number discounts.
4. `OrderProgram.primeSignedPrices_voronoi_upper_of_model` — end-to-end signed upper bound on
   `ZT.ofNat D_scale * (primeSignedPrices f B L).sum M (var 0)` from per-prime row bounds.
5. `OrderProgram.sourceDiscount_voronoi_le` — binary-ceiling natural upper bound on
   `B * sourceDiscountGeneral`.
6. `OrderProgram.under_prescribed_voronoi_of_general_rows` — end-to-end
   `RationalLogarithmRate.under` bound for the Voronoi + enlarged class number multi-charge row.
7. `TraceOrder.netOrderBudget_voronoi_upper_of_model` and
   `TraceOrder.primeSignedPrices_voronoi_upper_of_model` — specializations to `traceToOrderProgram`.

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GeneralRankSignedPrimeOrderBudget
  (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral netOrderBudgetGeneral
   netOrderBudget_le_of_retained_lower orderTotalGeneral order_total_bound_general
   order_total_le_net_general retainedDiscountGeneral retainedDiscount_multiCharge_column_eq
   sourceDiscountGeneral sourceDiscount_multiCharge_column_eq
   under_prescribed_of_general_order_rows)
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds
  (harmonicExponentSum harmonicValSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (harmonicUpper primeSignedPrices under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.Analysis.SignedPrimeCeilingAndMultiModulusBounds (multiChargeValBody)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column mask)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi (chargeValBound)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {D : PRAModel} {pt : D.V}
variable {D_scale r v P_pow k L_lift R t_steps ell a_level : PTm 1}
variable {c₀ c₁ c₂ c₃ c₄ D_def G B L M N e_v t_hor K₀ K₁ K₃ z_H z_U : PTm 1}
variable {principalBody selectionBody lossBody f_H f_U : PTm 2}
variable {f : ZT 2} {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: `OrderProgram.enlarged.classNumber` + `NewtonUnitMatrix.charge`
-- ============================================================================

theorem OrderProgram.sourceDiscount_voronoi_eq
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) :
    (sourceDiscountGeneral D_scale r v P_pow k R t_steps ell a_level
        (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G)
        lossBody (column B L) M ≐
      D_scale * (v * R *
          (c₀ * harmonicValSum B (fact L) M D_def +
           (c₁ + c₄) * harmonicValSum B (fact L) M P.enlarged.classNumber +
           c₂ * harmonicValSum B (fact L) M (NewtonUnitMatrix.charge N t_hor) +
           (c₃ + c₄) * harmonicValSum B (fact L) M G) +
        P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
      k * (r + num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hH1, hG1] => sourceDiscount_multiCharge_column_eq hH1 hG1

theorem OrderProgram.retainedDiscount_voronoi_eq
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) :
    (retainedDiscountGeneral D_scale r v P_pow k R t_steps ell a_level
        (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G)
        lossBody (column B L) M ≐
      D_scale * (v * R *
          (c₀ * harmonicValSum B (fact L) M D_def +
           (c₁ + c₄) * harmonicValSum B (fact L) M P.enlarged.classNumber +
           c₂ * harmonicValSum B (fact L) M (NewtonUnitMatrix.charge N t_hor) +
           (c₃ + c₄) * harmonicValSum B (fact L) M G) +
        P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
      k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hH1, hG1] => retainedDiscount_multiCharge_column_eq hH1 hG1

theorem OrderProgram.retainedDiscount_voronoi_lower_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt) (he_v : le one e_v ∈ theory D pt)
    (het : lt e_v t_hor ∈ theory D pt) (hG1 : le one G ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e_v) ∈ theory D pt) :
    le (D_scale * (v * R *
            ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U) +
          P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
        k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0))
      (retainedDiscountGeneral D_scale r v P_pow k R t_steps ell a_level
        (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
          (NewtonUnitMatrix.charge N t_hor) G)
        lossBody (column B L) M) ∈ theory D pt := by
  have hlo := OrderProgram.column_multiCharge_voronoi_lower_of_model
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (B := B) (L := L) ord hN he_v het hG1 hpt_H hpt_U
  exact ipra_fact [hlo] => by
    have hscaled := mul_le_mul_left (D_scale * (v * R)) hlo
    ipra_le [retainedDiscountGeneral] sl hscaled

theorem OrderProgram.netOrderBudget_voronoi_upper_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt) (he_v : le one e_v ∈ theory D pt)
    (het : lt e_v t_hor ∈ theory D pt) (hG1 : le one G ∈ theory D pt)
    (hell : lt ell M ∈ theory D pt)
    (paid : endpointsPaidGeneral D_scale r P_pow k L_lift
      principalBody selectionBody lossBody B L M ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e_v) ∈ theory D pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N t_hor) G
    let discLo := D_scale * (v * R *
            ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U) +
          P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
        k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)
    zle (orderTotalGeneral D_scale r v P_pow k L_lift R t_steps ell a_level
          principalBody selectionBody charge lossBody B L M)
        (ZT.ofNat B * ⟨D_scale * (k * r * L_lift * ap2 (sumF (principalBody * column B L)) M (var 0)),
          discLo⟩) ∈ theory D pt := by
  intro charge discLo
  have hlo := OrderProgram.retainedDiscount_voronoi_lower_of_model
    (D_scale := D_scale) (r := r) (v := v) (P_pow := P_pow) (k := k) (R := R)
    (t_steps := t_steps) (ell := ell) (a_level := a_level)
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (B := B) (L := L) (lossBody := lossBody)
    ord hN he_v het hG1 hpt_H hpt_U
  exact ipra_fact [hell, paid, hlo] => by
    have h1 := order_total_le_net_general D_scale r v P_pow k L_lift R t_steps ell a_level
      principalBody selectionBody charge lossBody B L M hell paid
    have h2 := netOrderBudget_le_of_retained_lower D_scale r v P_pow k L_lift R t_steps ell a_level
      principalBody charge lossBody B L M discLo hlo
    ipra_zle zsl h1 + 𝔞 B * zsl h2

theorem OrderProgram.primeSignedPrices_voronoi_upper_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt) (he_v : le one e_v ∈ theory D pt)
    (het : lt e_v t_hor ∈ theory D pt) (hG1 : le one G ∈ theory D pt)
    (hell : lt ell M ∈ theory D pt)
    (paid : endpointsPaidGeneral D_scale r P_pow k L_lift
      principalBody selectionBody lossBody B L M ∈ theory D pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P_pow k R t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
              (NewtonUnitMatrix.charge N t_hor) G) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k L_lift
          principalBody selectionBody) p (var 0)))) ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) P.enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e_v) ∈ theory D pt) :
    let discLo := D_scale * (v * R *
            ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U) +
          P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
        k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)
    zle (ZT.ofNat D_scale * (primeSignedPrices f B L).sum M (var 0))
        (ZT.ofNat B * ⟨D_scale * (k * r * L_lift * ap2 (sumF (principalBody * column B L)) M (var 0)),
          discLo⟩) ∈ theory D pt := by
  intro discLo
  have htot := order_total_bound_general f D_scale r v P_pow k L_lift R t_steps ell a_level
    principalBody selectionBody
    (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N t_hor) G)
    lossBody B L M hrows
  have hnet := OrderProgram.netOrderBudget_voronoi_upper_of_model
    (D_scale := D_scale) (r := r) (v := v) (P_pow := P_pow) (k := k) (L_lift := L_lift)
    (R := R) (t_steps := t_steps) (ell := ell) (a_level := a_level)
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    (D_def := D_def) (B := B) (L := L) (t_hor := t_hor)
    ord hN he_v het hG1 hell paid hpt_H hpt_U
  exact ipra_fact [htot, hnet] => by
    ipra_zle zsl htot + zsl hnet

theorem OrderProgram.sourceDiscount_voronoi_le
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hN : le (num 6) N ∈ theory D pt)
    (hD1 : le one D_def ∈ theory D pt) (hDb : le D_def (pw two K₀) ∈ theory D pt)
    (hHb : le P.enlarged.classNumber (pw two K₁) ∈ theory D pt)
    (hG1 : le one G ∈ theory D pt) (hGb : le G (pw two K₃) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (B * sourceDiscountGeneral D_scale r v P_pow k R t_steps ell a_level
          (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
            (NewtonUnitMatrix.charge N t_hor) G)
          lossBody (column B L) M)
      (D_scale * (v * R *
          ((c₀ * K₀ + (c₁ + c₄) * K₁ + c₂ * chargeValBound N t_hor + (c₃ + c₄) * K₃) *
            harmonicUpper two B L) +
          B * (P_pow * r * (a_level * inst2 (column B L) ell (var 0)))) +
        B * (k * (r + num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0))) ∈
      theory D pt := by
  have hcol := OrderProgram.column_multiCharge_voronoi_le
    (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (t_hor := t_hor)
    ord hN hD1 hDb hHb hG1 hGb hB hL h3
  exact ipra_fact [hcol] => by
    have hscaled := mul_le_mul_left (D_scale * (v * R)) hcol
    ipra_le [sourceDiscountGeneral] sl hscaled

theorem OrderProgram.under_prescribed_voronoi_of_general_rows
    (hD : le one D_scale ∈ theory D pt)
    (hB : le one B ∈ theory D pt)
    (hL : le (B * M) L ∈ theory D pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P_pow k R t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
              (NewtonUnitMatrix.charge N t_hor) G) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k L_lift
          principalBody selectionBody) p (var 0)))) ∈ theory D pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N t_hor) G
    let a := allowanceRowGeneral D_scale r P_pow k L_lift principalBody selectionBody
    let b := discountRowGeneral D_scale r v P_pow k R t_steps ell a_level charge lossBody
    let X := RationalPrimeValuation.prescribed f (var 0) M
    under (IntOrder.zabs (RationalSupMetric.numeratorOf X))
      (RationalSupMetric.denominatorOf X) (D_scale * (B * fact L))
      ⟨B * ap2 (sumF (a * column B L)) M (var 0) + fact L * ap2 (sumF (a * mask)) M (var 0),
       B * ap2 (sumF (b * column B L)) M (var 0)⟩ ∈ theory D pt :=
  under_prescribed_of_general_order_rows f D_scale r v P_pow k L_lift R t_steps ell a_level
    principalBody selectionBody
    (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def P.enlarged.classNumber
      (NewtonUnitMatrix.charge N t_hor) G)
    lossBody B L M hD hB hL hrows

-- ============================================================================
-- Section 2: Specializations to `traceToOrderProgram A c`
-- ============================================================================

theorem TraceOrder.netOrderBudget_voronoi_upper_of_model (c : PTm 1)
    (hidx : Supported (theory D pt) (fun Γ => IndexData Γ A c))
    (hN : le (num 6) N ∈ theory D pt) (he_v : le one e_v ∈ theory D pt)
    (het : lt e_v t_hor ∈ theory D pt) (hG1 : le one G ∈ theory D pt)
    (hell : lt ell M ∈ theory D pt)
    (paid : endpointsPaidGeneral D_scale r P_pow k L_lift
      principalBody selectionBody lossBody B L M ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e_v) ∈ theory D pt) :
    let charge := multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
      (traceToOrderProgram A c).enlarged.classNumber (NewtonUnitMatrix.charge N t_hor) G
    let discLo := D_scale * (v * R *
            ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U) +
          P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
        k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)
    zle (orderTotalGeneral D_scale r v P_pow k L_lift R t_steps ell a_level
          principalBody selectionBody charge lossBody B L M)
        (ZT.ofNat B * ⟨D_scale * (k * r * L_lift * ap2 (sumF (principalBody * column B L)) M (var 0)),
          discLo⟩) ∈ theory D pt :=
  OrderProgram.netOrderBudget_voronoi_upper_of_model (traceToOrderProgram_mem_orderData hidx)
    hN he_v het hG1 hell paid hpt_H hpt_U

theorem TraceOrder.primeSignedPrices_voronoi_upper_of_model (c : PTm 1)
    (hidx : Supported (theory D pt) (fun Γ => IndexData Γ A c))
    (hN : le (num 6) N ∈ theory D pt) (he_v : le one e_v ∈ theory D pt)
    (het : lt e_v t_hor ∈ theory D pt) (hG1 : le one G ∈ theory D pt)
    (hell : lt ell M ∈ theory D pt)
    (paid : endpointsPaidGeneral D_scale r P_pow k L_lift
      principalBody selectionBody lossBody B L M ∈ theory D pt)
    (hrows : ∀ p : PTm 1, lt p M ∈ theory D pt →
      (prime p ⟶ zle (ZT.ofNat D_scale * f.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D_scale r v P_pow k R t_steps ell a_level
            (multiChargeValBody c₀ c₁ c₂ c₃ c₄ D_def
              (traceToOrderProgram A c).enlarged.classNumber
              (NewtonUnitMatrix.charge N t_hor) G) lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D_scale r P_pow k L_lift
          principalBody selectionBody) p (var 0)))) ∈ theory D pt)
    (hpt_H : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_H p z_H)) (traceToOrderProgram A c).enlarged.classNumber ∈ theory D pt)
    (hpt_U : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f_U p z_U)) (NewtonUnitMatrix.term N e_v) ∈ theory D pt) :
    let discLo := D_scale * (v * R *
            ((c₁ + c₄) * harmonicExponentSum B (fact L) f_H M z_H +
             c₂ * pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f_U M z_U) +
          P_pow * r * (a_level * inst2 (column B L) ell (var 0))) +
        k * (num 18 * t_steps) * ap2 (sumF (lossBody * column B L)) M (var 0)
    zle (ZT.ofNat D_scale * (primeSignedPrices f B L).sum M (var 0))
        (ZT.ofNat B * ⟨D_scale * (k * r * L_lift * ap2 (sumF (principalBody * column B L)) M (var 0)),
          discLo⟩) ∈ theory D pt :=
  OrderProgram.primeSignedPrices_voronoi_upper_of_model (traceToOrderProgram_mem_orderData hidx)
    hN he_v het hG1 hell paid hrows hpt_H hpt_U

#print axioms OrderProgram.sourceDiscount_voronoi_eq
#print axioms OrderProgram.retainedDiscount_voronoi_eq
#print axioms OrderProgram.retainedDiscount_voronoi_lower_of_model
#print axioms OrderProgram.netOrderBudget_voronoi_upper_of_model
#print axioms OrderProgram.primeSignedPrices_voronoi_upper_of_model
#print axioms OrderProgram.sourceDiscount_voronoi_le
#print axioms OrderProgram.under_prescribed_voronoi_of_general_rows
#print axioms TraceOrder.netOrderBudget_voronoi_upper_of_model
#print axioms TraceOrder.primeSignedPrices_voronoi_upper_of_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
