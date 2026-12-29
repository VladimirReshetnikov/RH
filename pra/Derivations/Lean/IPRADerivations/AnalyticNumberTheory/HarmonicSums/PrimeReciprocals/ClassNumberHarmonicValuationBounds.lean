import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.HarmonicWeightedValuationBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiHarmonicValuationBounds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MultiPrimeClassNumberAndIndexBounds

/-! # Harmonic-logarithm valuation bounds for class numbers, index orders, and Voronoi charges

Connects `HarmonicWeightedValuationBounds`, `VoronoiHarmonicValuationBounds`, and
`MultiPrimeClassNumberAndIndexBounds` to prove (in arbitrary `PRAModel`s, arity `1`):
1. `OrderProgram.enlarged.classNumber` harmonic-logarithm lower bounds from pointwise
   prime-power divisibility, unconditional binary-ceiling upper bounds (including via
   `TerminalGainWeight.column B L`), and two-sided `RationalLogarithmRate.under` bounds.
2. `TraceOrder.indexOrder` monotonicity from `enlarged.classNumber` and binary-ceiling
   upper bounds (including via `TerminalGainWeight.column B L`).
3. Composite linear-combination upper bounds on `TerminalGainWeight.column B L`
   (`composite_column_val_sum_upper`) and the joint two-sided sandwich on
   `NewtonUnitMatrix.charge` (`Voronoi_harmonic_amplified_and_bounded_of_model`).

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter

open_ipra
open LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds
  (column_linear_val_sum_eq column_val_sum_eq harmonicExponentSum
   harmonicValSum harmonicValSum_le_of_le_two_pow harmonicValSum_lower_of_primewiseDvd
   harmonicValSum_mono_of_dvd logNum_two_mul_exponentSum_le under_reciprocal_of_pos
   under_smooth_of_below valSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (harmonicUpper under)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (below below_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound (logNum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term column_charge_sum_le)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums (exponentSum)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {D : PRAModel} {pt : D.V}
variable {B F L M N K K₁ K₂ c₁ c₂ e t_hor z H U : PTm 1}
variable {f : PTm 2} {P : OrderProgram} {A : TraceOrder 1}

-- ============================================================================
-- Section 1: `OrderProgram.enlarged.classNumber` harmonic valuation bounds
-- ============================================================================

theorem OrderProgram.harmonicValSum_lower_of_model
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) P.enlarged.classNumber ∈ theory D pt) :
    le (harmonicExponentSum B F f M z) (harmonicValSum B F M P.enlarged.classNumber)
        ∈ theory D pt ∧
      le (logNum B F two * exponentSum f M z) (harmonicValSum B F M P.enlarged.classNumber)
        ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have hd := primewiseDvd_of_model D pt f M z P.enlarged.classNumber hpt
  have h1 : le (harmonicExponentSum B F f M z) (harmonicValSum B F M P.enlarged.classNumber)
      ∈ theory D pt :=
    ipra_fact [hH1, hd] => harmonicValSum_lower_of_primewiseDvd B F f hH1 hd
  have h2 : le (logNum B F two * exponentSum f M z) (harmonicValSum B F M P.enlarged.classNumber)
      ∈ theory D pt :=
    ipra_fact [h1] => le_trans (logNum_two_mul_exponentSum_le B F f M z) h1
  exact ⟨h1, h2⟩

theorem OrderProgram.harmonicValSum_upper_of_le_two_pow
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hub : le P.enlarged.classNumber (pw two K) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (B * harmonicValSum B (fact L) M P.enlarged.classNumber) (K * harmonicUpper two B L)
        ∈ theory D pt ∧
      le (B * ap2 (sumF (val (var 0) (Syn.shift P.enlarged.classNumber) * column B L)) M (var 0))
        (K * harmonicUpper two B L) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have h1 : le (B * harmonicValSum B (fact L) M P.enlarged.classNumber)
      (K * harmonicUpper two B L) ∈ theory D pt :=
    ipra_fact [hH1, hub, hB, hL, h3] => harmonicValSum_le_of_le_two_pow hH1 hub hB hL h3
  have h2 : le
      (B * ap2 (sumF (val (var 0) (Syn.shift P.enlarged.classNumber) * column B L)) M (var 0))
      (K * harmonicUpper two B L) ∈ theory D pt :=
    ipra_fact [h1] =>
      le_congr (congrMul (.eqRefl B) (column_val_sum_eq B L M P.enlarged.classNumber)).eqSymm
        (.eqRefl _) h1
  exact ⟨h1, h2⟩

theorem OrderProgram.under_reciprocal_enlarged_classNumber
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt) :
    under one P.enlarged.classNumber (fact L)
      (- ZT.ofNat (harmonicValSum B (fact L) M P.enlarged.classNumber)) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  exact ipra_fact [hH1, hB, hL] => under_reciprocal_of_pos hH1 hB hL

theorem OrderProgram.under_enlarged_classNumber_of_lt
    (ord : orderData P.E P.e P.d P.D ∈ theory D pt)
    (hlt : lt P.enlarged.classNumber M ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt) :
    under P.enlarged.classNumber one (B * fact L)
      (ZT.ofNat (B * harmonicValSum B (fact L) M P.enlarged.classNumber +
        fact L * valSum M P.enlarged.classNumber)) ∈ theory D pt := by
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have hbel : below P.enlarged.classNumber M ∈ theory D pt :=
    ipra_fact [hH1, hlt] => below_of_lt hH1 hlt
  exact ipra_fact [hH1, hbel, hB, hL] => under_smooth_of_below hH1 hbel hB hL

-- ============================================================================
-- Section 2: `TraceOrder.indexOrder` harmonic valuation bounds
-- ============================================================================

theorem TraceOrder.harmonicValSum_enlarged_le_indexOrder
    (h : Supported (theory D pt) (fun Γ => IndexData Γ A c₁)) :
    le (harmonicValSum B F M (traceToOrderProgram A c₁).enlarged.classNumber)
        (harmonicValSum B F M (A.indexOrder c₁)) ∈ theory D pt ∧
      le (ap2 (sumF (val (var 0) (Syn.shift (traceToOrderProgram A c₁).enlarged.classNumber) *
            column B L)) M (var 0))
        (ap2 (sumF (val (var 0) (Syn.shift (A.indexOrder c₁)) * column B L)) M (var 0))
        ∈ theory D pt := by
  have ord := traceToOrderProgram_mem_orderData h
  have hH1 := OrderProgram.enlarged_classNumber_one_le ord
  have hdvd := TraceOrder.enlarged_classNumber_dvd h
  obtain ⟨_, uses, data⟩ := h.obtain_context
  have hI1 : le one (A.indexOrder c₁) ∈ theory D pt := of_derivation uses data.bounds.andE₁
  have h1 : le (harmonicValSum B F M (traceToOrderProgram A c₁).enlarged.classNumber)
      (harmonicValSum B F M (A.indexOrder c₁)) ∈ theory D pt :=
    ipra_fact [hH1, hI1, hdvd] => harmonicValSum_mono_of_dvd B F M hH1 hI1 hdvd
  have h2 : le (harmonicValSum B (fact L) M (traceToOrderProgram A c₁).enlarged.classNumber)
      (harmonicValSum B (fact L) M (A.indexOrder c₁)) ∈ theory D pt :=
    ipra_fact [hH1, hI1, hdvd] => harmonicValSum_mono_of_dvd B (fact L) M hH1 hI1 hdvd
  have hcol : le
      (ap2 (sumF (val (var 0) (Syn.shift (traceToOrderProgram A c₁).enlarged.classNumber) *
          column B L)) M (var 0))
      (ap2 (sumF (val (var 0) (Syn.shift (A.indexOrder c₁)) * column B L)) M (var 0))
      ∈ theory D pt :=
    ipra_fact [h2] =>
      le_congr (column_val_sum_eq B L M _).eqSymm (column_val_sum_eq B L M _).eqSymm h2
  exact ⟨h1, hcol⟩

theorem TraceOrder.harmonicValSum_indexOrder_upper_of_le_two_pow
    (h : Supported (theory D pt) (fun Γ => IndexData Γ A c₁))
    (hub : le (A.indexOrder c₁) (pw two K) ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt) :
    le (B * harmonicValSum B (fact L) M (A.indexOrder c₁)) (K * harmonicUpper two B L)
        ∈ theory D pt ∧
      le (B * ap2 (sumF (val (var 0) (Syn.shift (A.indexOrder c₁)) * column B L)) M (var 0))
        (K * harmonicUpper two B L) ∈ theory D pt ∧
      le (B * harmonicValSum B (fact L) M (traceToOrderProgram A c₁).enlarged.classNumber)
        (K * harmonicUpper two B L) ∈ theory D pt := by
  obtain ⟨_, uses, data⟩ := h.obtain_context
  have hI1 : le one (A.indexOrder c₁) ∈ theory D pt := of_derivation uses data.bounds.andE₁
  have hmono := (TraceOrder.harmonicValSum_enlarged_le_indexOrder
    (B := B) (F := fact L) (L := L) (M := M) h).1
  have h1 : le (B * harmonicValSum B (fact L) M (A.indexOrder c₁))
      (K * harmonicUpper two B L) ∈ theory D pt :=
    ipra_fact [hI1, hub, hB, hL, h3] => harmonicValSum_le_of_le_two_pow hI1 hub hB hL h3
  have h2 : le (B * ap2 (sumF (val (var 0) (Syn.shift (A.indexOrder c₁)) * column B L)) M (var 0))
      (K * harmonicUpper two B L) ∈ theory D pt :=
    ipra_fact [h1] =>
      le_congr (congrMul (.eqRefl B) (column_val_sum_eq B L M (A.indexOrder c₁))).eqSymm
        (.eqRefl _) h1
  have h3' : le (B * harmonicValSum B (fact L) M (traceToOrderProgram A c₁).enlarged.classNumber)
      (K * harmonicUpper two B L) ∈ theory D pt :=
    ipra_fact [hmono, h1] => le_trans (mul_le_mul_left B hmono) h1
  exact ⟨h1, h2, h3'⟩

-- ============================================================================
-- Section 3: Composite `column` upper bound & Voronoi harmonic sandwich
-- ============================================================================

/-- Zero-`GRH` linear-combination upper bound on `TerminalGainWeight.column B L` for any pair of
positive integers `H ≤ 2^K₁`, `U ≤ 2^K₂` at horizon `B * M ≤ L`, `B * 3 ≤ L`. -/
theorem composite_column_val_sum_upper {Δ : List (Fm PTm 1)}
    (hH1 : Δ ⊢[PRAAx] le one H) (hHb : Δ ⊢[PRAAx] le H (pw two K₁))
    (hU1 : Δ ⊢[PRAAx] le one U) (hUb : Δ ⊢[PRAAx] le U (pw two K₂))
    (hB : Δ ⊢[PRAAx] le one B) (hL : Δ ⊢[PRAAx] le (B * M) L)
    (h3 : Δ ⊢[PRAAx] le (B * num 3) L) :
    Δ ⊢[PRAAx]
      le (B * ap2 (sumF ((Syn.shift c₁ * val (var 0) (Syn.shift H) +
                          Syn.shift c₂ * val (var 0) (Syn.shift U)) * column B L)) M (var 0))
         ((c₁ * K₁ + c₂ * K₂) * harmonicUpper two B L) := by
  have heq := column_linear_val_sum_eq (Δ := Δ) B L M c₁ c₂ H U
  have hu1 := harmonicValSum_le_of_le_two_pow hH1 hHb hB hL h3
  have hu2 := harmonicValSum_le_of_le_two_pow hU1 hUb hB hL h3
  have hsum : Δ ⊢[PRAAx]
      le (c₁ * (B * harmonicValSum B (fact L) M H) + c₂ * (B * harmonicValSum B (fact L) M U))
         (c₁ * (K₁ * harmonicUpper two B L) + c₂ * (K₂ * harmonicUpper two B L)) :=
    add_le_add₂ (mul_le_mul_left c₁ hu1) (mul_le_mul_left c₂ hu2)
  exact le_congr (congrMul (.eqRefl B) heq).eqSymm (.eqRefl _)
    (le_congr (by ipra_ring) (by ipra_ring) hsum)

/-- Joint two-sided harmonic-logarithm sandwich on `NewtonUnitMatrix.charge N t_hor` along
`TerminalGainWeight.column B L` in any `PRAModel`. -/
theorem Voronoi_harmonic_amplified_and_bounded_of_model
    (hN : le (num 6) N ∈ theory D pt) (he : le one e ∈ theory D pt)
    (het : lt e t_hor ∈ theory D pt)
    (hB : le one B ∈ theory D pt) (hL : le (B * M) L ∈ theory D pt)
    (h3 : le (B * num 3) L ∈ theory D pt)
    (hpt : ∀ p : PTm 1, lt p M ∈ theory D pt → prime p ∈ theory D pt →
      dvd (pw p (inst2 f p z)) (NewtonUnitMatrix.term N e) ∈ theory D pt) :
    le (pw (N + t_hor + num 3) (num 20) * (B * harmonicExponentSum B (fact L) f M z))
        (B * ap2 (sumF (val (var 0) (Syn.shift (NewtonUnitMatrix.charge N t_hor)) *
          column B L)) M (var 0)) ∈ theory D pt ∧
      le (B * ap2 (sumF (val (var 0) (Syn.shift (NewtonUnitMatrix.charge N t_hor)) *
          column B L)) M (var 0))
        (Voronoi.chargeValBound N t_hor * harmonicUpper two B L) ∈ theory D pt := by
  have hd := primewiseDvd_of_model D pt f M z (NewtonUnitMatrix.term N e) hpt
  have hlow : le
      (pw (N + t_hor + num 3) (num 20) * (B * harmonicExponentSum B (fact L) f M z))
      (B * ap2 (sumF (val (var 0) (Syn.shift (NewtonUnitMatrix.charge N t_hor)) *
        column B L)) M (var 0)) ∈ theory D pt :=
    ipra_fact [hN, he, het, hd] => by
      let Γ₀ : List (Fm PTm 1) :=
        [le (num 6) N, le one e, lt e t_hor,
         WeightedValuationSums.primewiseDvd f M z (NewtonUnitMatrix.term N e)]
      have hamp := amplified_harmonicExponentSum_le_charge_of_primewiseDvd_term
        B (fact L) f hN he het hd
      have hr : Γ₀ ⊢[PRAAx]
          B * (pw (N + t_hor + num 3) (num 20) * harmonicExponentSum B (fact L) f M z) ≐
          pw (N + t_hor + num 3) (num 20) * (B * harmonicExponentSum B (fact L) f M z) := by
        ipra_ring
      have hmul := le_congr hr (.eqRefl _) (mul_le_mul_left B hamp)
      exact le_congr (.eqRefl _)
        (congrMul (.eqRefl B) (column_val_sum_eq B L M (NewtonUnitMatrix.charge N t_hor))).eqSymm
        hmul
  have hup : le
      (B * ap2 (sumF (val (var 0) (Syn.shift (NewtonUnitMatrix.charge N t_hor)) *
        column B L)) M (var 0))
      (Voronoi.chargeValBound N t_hor * harmonicUpper two B L) ∈ theory D pt :=
    ipra_fact [hN, hB, hL, h3] => column_charge_sum_le hN hB hL h3
  exact ⟨hlow, hup⟩

#print axioms OrderProgram.harmonicValSum_lower_of_model
#print axioms OrderProgram.harmonicValSum_upper_of_le_two_pow
#print axioms OrderProgram.under_reciprocal_enlarged_classNumber
#print axioms OrderProgram.under_enlarged_classNumber_of_lt
#print axioms TraceOrder.harmonicValSum_enlarged_le_indexOrder
#print axioms TraceOrder.harmonicValSum_indexOrder_upper_of_le_two_pow
#print axioms composite_column_val_sum_upper
#print axioms Voronoi_harmonic_amplified_and_bounded_of_model

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors.CyclicCharacter
