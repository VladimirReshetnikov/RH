import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GeneralRankGramPriceCancellation
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalReciprocalCeilingRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeRate
import IPRADerivations.Foundations.MeshScaleTransferAndElimination

/-! # General-rank `(r, v)` prescribed quotient-by-ceiling Gram comparisons

Connects `MeshScaleTransferAndElimination`, `GeneralRankGramPriceCancellation`,
`RationalReciprocalCeilingRate.under_divide_ceiling`, and `RationalSignedPrimeRate`
outside `GRH/` with zero `GRH/` imports:
1. `ceilingLift`, `prescribedQuotient`, `gramCrossComparison`, and explicit
   substitution lemmas `subst_ceilingLift`, `subst_gramCrossComparison`.
2. `ceilingLift_nonzero` and `prescribedQuotient_nonzero_and_split`.
3. `under_and_gramCross_of_sample_budget`, `under_frame_of_gramCross`, and
   `signedBlockPrice_estimate_of_gramCross`.
4. `centered_est_of_scalar_near_general`.
5. End-to-end `PRAModel` theorems `gramCross_prescribedQuotient_of_centered_general`
   and `gramCross_prescribedQuotient_of_scalar_near_general`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat)
open GammaEulerMesh (factorial_positive)
open Products (fact)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (multiply recode_equal)
open RationalDivision (divide multiply_divide_cancel)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalLogarithmRate (bottom fits paid primeSignedPrices top under under_divide_ceiling
  under_of_ceiling under_signed_prescribed)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_iff_of_representation
  nonzero_mul_iff prescribed prescribed_nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open GeneralRankGramPriceCancellation (allowanceGeneral sample_gram_budget_of_centered_general)
open GeneralRankSignedPrimeOrderBudget (allowanceRowGeneral discountRowGeneral endpointsPaidGeneral
  retainedDiscountGeneral)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MeshScaleTransfer (class_upper_of_scalar_near_bound)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SignedFloor (signedBlockPrice signedBlockPrice_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Normalized reciprocal exponential ceiling used as the divisor lift. -/
def ceilingLift (A : PTm n) (lift : ZT n) : PTm n :=
  normalize (ZT.ofNat (bottom A lift)) (top A lift)

/-- Prescribed signed prime product divided by `ceilingLift A lift`. -/
def prescribedQuotient (f_orders : ZT 2) (N A : PTm 1) (lift : ZT 1) : PTm 1 :=
  divide (prescribed f_orders (var 0) N) (ceilingLift A lift)

/-- Cross-multiplied rational ceiling comparison corresponding to
`log |g| ≤ (frame - 1) / K` rounded up via `top`/`bottom`. -/
def gramCrossComparison (g K : PTm n) (frame : ZT n) : Fm PTm n :=
  le (zabs (numeratorOf g) * bottom K (frame - ZT.ofNat one))
    (top K (frame - ZT.ofNat one) * denominatorOf g)

theorem subst_ceilingLift {m : ℕ} (σ : Fin n → PTm m) (A : PTm n) (lift : ZT n) :
    Syn.subst σ (ceilingLift A lift) = ceilingLift (Syn.subst σ A) (lift.subst σ) := by
  simp only [ceilingLift, RationalIntegerNormalization.subst_normalize, ZT.subst_ofNat,
    RationalLogarithmRate.subst_bottom, RationalLogarithmRate.subst_top]

theorem subst_gramCrossComparison {m : ℕ} (σ : Fin n → PTm m) (g K : PTm n) (frame : ZT n) :
    (gramCrossComparison g K frame).subst σ =
      gramCrossComparison (Syn.subst σ g) (Syn.subst σ K) (frame.subst σ) := by
  simp only [gramCrossComparison, subst_le, PTm.subst_mul, IntOrder.subst_zabs,
    RationalSupMetric.subst_numeratorOf, RationalSupMetric.subst_denominatorOf,
    RationalLogarithmRate.subst_bottom, RationalLogarithmRate.subst_top,
    ZT.subst_sub, ZT.subst_ofNat, one, PTm.subst_succ, PTm.subst_zero]

/-- The reciprocal ceiling lift is always nonzero when `1 ≤ A`. -/
theorem ceilingLift_nonzero {A : PTm n} {lift : ZT n}
    (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] nonzero (ceilingLift A lift) := by
  have hpaid := paid A lift hA
  have htop : Γ ⊢[PRAAx] le one (top A lift) := hpaid.andE₁.andE₁
  have hbot : Γ ⊢[PRAAx] le one (bottom A lift) := hpaid.andE₁.andE₂
  have hrep := normalize_preserves_value (ZT.ofNat (bottom A lift)) (top A lift) htop
  exact (nonzero_iff_of_representation htop hrep).iffMpr
    (le_congr (.eqRefl one) (zabs_ofNat (bottom A lift)).eqSymm hbot)

/-- Dividing `prescribed f_orders (var 0) N` by `ceilingLift A lift` yields two
nonzero rational codes whose product equals `prescribed f_orders (var 0) N`. -/
theorem prescribedQuotient_nonzero_and_split {Δ : List (Fm PTm 1)}
    (f_orders : ZT 2) (N A : PTm 1) (lift : ZT 1)
    (hA : Δ ⊢[PRAAx] le one A) :
    let g := prescribedQuotient f_orders N A lift
    let y := ceilingLift A lift
    Δ ⊢[PRAAx] nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (prescribed f_orders (var 0) N) := by
  intro g y
  let Q := prescribed f_orders (var 0) N
  have hy : Δ ⊢[PRAAx] nonzero y := ceilingLift_nonzero hA
  have eq : Δ ⊢[PRAAx] rationalEq (multiply g y) Q :=
    rationalEq_congr (multiply_divide_cancel Q y hy).eqSymm (.eqRefl _) (recode_equal Q)
  have hg : Δ ⊢[PRAAx] nonzero g :=
    ((nonzero_mul_iff g y).iffMp ((nonzero_iff_of_rationalEq eq).iffMpr
      (prescribed_nonzero f_orders (var 0) N))).andE₁
  exact .andI hg (.andI hy eq)

/-- From a `sampleBudgetAt`-shaped inequality, deduce both `under` at `frame - 1`
and `gramCrossComparison` at `frame` for `prescribedQuotient f_orders N A lift`. -/
theorem under_and_gramCross_of_sample_budget {Δ : List (Fm PTm 1)}
    (f_orders : ZT 2) (N A B L K : PTm 1) (lift frame : ZT 1)
    (hb : Δ ⊢[PRAAx] le one B) (hl : Δ ⊢[PRAAx] le (B * N) L)
    (hA : Δ ⊢[PRAAx] le one A) (hK : Δ ⊢[PRAAx] le one K)
    (budget : Δ ⊢[PRAAx] zle
      (ZT.ofNat K * (ZT.ofNat A * (primeSignedPrices f_orders B L).sum N (var 0) +
        ZT.ofNat (B * fact L) * (lift + ZT.ofNat one)))
      (ZT.ofNat ((B * fact L) * A) * (frame - ZT.ofNat one))) :
    let g := prescribedQuotient f_orders N A lift
    Δ ⊢[PRAAx] under (zabs (numeratorOf g)) (denominatorOf g) K (frame - ZT.ofNat one) ⋏
      gramCrossComparison g K frame := by
  intro g
  have ht := Common.one_le_mul _ _ hb (factorial_positive L)
  have rate := under_signed_prescribed f_orders N B L hb hl
  have hu : Δ ⊢[PRAAx] under (zabs (numeratorOf g)) (denominatorOf g) K (frame - ZT.ofNat one) :=
    under_divide_ceiling (X := prescribed f_orders (var 0) N) (price := lift)
      ht hA hK rate budget
  exact .andI hu (fits _ _ K (frame - ZT.ofNat one) hK hu)

/-- Recover `under` at `frame` from `gramCrossComparison` for any nonzero code `g`. -/
theorem under_frame_of_gramCross {g K : PTm n} {frame : ZT n}
    (hK : Γ ⊢[PRAAx] le one K) (hg : Γ ⊢[PRAAx] nonzero g)
    (hcross : Γ ⊢[PRAAx] gramCrossComparison g K frame) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf g)) (denominatorOf g) K frame :=
  under_of_ceiling _ _ K frame hK (.andI hg (denominator_positive g)) hcross

/-- Pair `under` at `signedBlockPrice` with its upper bound from `zfloor_bounds`. -/
theorem signedBlockPrice_estimate_of_gramCross {g K P v r W Z : PTm n} {N_col β : ZT n}
    (hK : Γ ⊢[PRAAx] le one K) (hw : Γ ⊢[PRAAx] le one W)
    (hg : Γ ⊢[PRAAx] nonzero g)
    (hcross : Γ ⊢[PRAAx] gramCrossComparison g K (signedBlockPrice P v r W Z N_col β)) :
    let frame := signedBlockPrice P v r W Z N_col β
    Γ ⊢[PRAAx] under (zabs (numeratorOf g)) (denominatorOf g) K frame ⋏
      zle (ZT.ofNat W * (frame + ZT.ofNat (P * r)))
        (ZT.ofNat (P * r) * N_col +
          ZT.ofNat W * (ZT.ofNat P * (ZT.ofNat (r * Z) + ZT.ofNat (monus v r) * β))) := by
  intro frame
  exact .andI (under_frame_of_gramCross hK hg hcross)
    (signedBlockPrice_upper P v r W Z N_col β hw)

/-- Produce the centered `est` hypothesis of `GeneralRankGramPriceCancellation`
directly from a mesh-free scalar near bound via `class_upper_of_scalar_near_bound`. -/
theorem centered_est_of_scalar_near_general
    {r v K V D F P S E c m a b f G Q H δ : PTm n}
    {q Z H_mesh C U_den X_amt Y_amt gp gn E_err e_err T W w R_slack P_log X d A_log : PTm n}
    (pos_qZ : Γ ⊢[PRAAx] le one (q * Z))
    (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] K * b ≐ H_mesh * (q * Z) * S * C * U_den)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U_den) * X_amt)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U_den) * Y_amt)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E_err)
    (mesh_rev : Γ ⊢[PRAAx] le (V * F * Y_amt + V * H_mesh * gp)
      (V * F * X_amt + V * H_mesh * gn + e_err))
    (paid_err : Γ ⊢[PRAAx] le (num 3 * (m * U_den) * e_err) (V * F * E_err))
    (count_eq : Γ ⊢[PRAAx] f ≐ c * q)
    (balance : Γ ⊢[PRAAx] q * Z * (S * c * m * H) + S * Z * R_slack + E * m * b * gp ≐
      q * Z * (S * c * E * a * P_log + E * m * X) + E * m * b * gn +
        E * S * a * Z * (m * d + num 32 * f * A_log))
    (room : Γ ⊢[PRAAx] le R_slack (f * E * a * (num 4 * F + num 32 * A_log)))
    (scalar : Γ ⊢[PRAAx] le
      (num 3 * (V * D * P * F * r) * T + (V * D * P * F * r) * w)
      (num 3 * (V * D * P * F * r) * W +
        num 3 * allowanceGeneral r v K V D F P m a f G Q δ)) :
    Γ ⊢[PRAAx] le (K * (V * D * P * F * r) * (S * c * E * a * P_log + E * m * X))
      (K * (V * D * P * F * r) * S * c * (m * H + num 4 * E * a * F) +
        E * S * F * allowanceGeneral r v K V D F P m a f G Q δ) :=
  class_upper_of_scalar_near_bound q Z S V F H_mesh K b (V * D * P * F * r) C m U_den
    X_amt Y_amt gp gn E_err e_err T W w c H R_slack E a P_log X d f A_log
    (allowanceGeneral r v K V D F P m a f G Q δ)
    pos_qZ hV scale ht hw hloss mesh_rev paid_err count_eq balance room scalar

/-- End-to-end `PRAModel` theorem: from general-rank per-prime rows and centered
Gram-lift-prime hypotheses, deduce `under` at `frame - 1`, `gramCrossComparison`,
and `under` at `frame` for `prescribedQuotient f_orders N (V * E) lift`. -/
theorem gramCross_prescribedQuotient_of_centered_general {M : PRAModel} {pt : M.V}
    (f_orders : ZT 2)
    (r v K V D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2)
    (lift frame : ZT 1)
    (hD : le one D ∈ theory M pt)
    (hB : le one B ∈ theory M pt) (hBL : le (B * N) L ∈ theory M pt)
    (hVE : le one (V * E) ∈ theory M pt) (hK : le one K ∈ theory M pt)
    (hr1 : le one r ∈ theory M pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory M pt)
    (pos : le one (P * fact L) ∈ theory M pt)
    (unit : le one (V * P * E * f * a) ∈ theory M pt)
    (power : (P ≐ k * S) ∈ theory M pt)
    (count : le c f ∈ theory M pt) (width : le (m * b) a ∈ theory M pt)
    (hell : lt ell N ∈ theory M pt)
    (paid_end : endpointsPaidGeneral D r P k m principalBody selectionBody lossBody B L N ∈ theory M pt)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat D * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D r v P k R_rank t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D r P k m
          principalBody selectionBody) p (var 0)))) ∈ theory M pt)
    (est :
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (K * (V * D * P * fact L * r) * (S * c * E * a * l + E * m * X))
        (K * (V * D * P * fact L * r) * S * c * (m * H + num 4 * E * a * fact L) +
          E * S * fact L * allowanceGeneral r v K V D (fact L) P m a f G Q δ) ∈ theory M pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V * E * (f * b) + num 4))) ∈ theory M pt)
    (lower : zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one)) ∈ theory M pt) :
    let g := prescribedQuotient f_orders N (V * E) lift
    (under (zabs (numeratorOf g)) (denominatorOf g) K (frame - ZT.ofNat one) ⋏
      gramCrossComparison g K frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K frame) ∈ theory M pt := by
  have hbud := sample_gram_budget_of_centered_general f_orders
    r v K V D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N
    principalBody selectionBody chargeRow lossBody lift frame
    hD hr1 h56 pos unit power count width hell paid_end hrows est upper lower
  ipra_derive [hB, hBL, hVE, hK, hbud]
  have hpair := under_and_gramCross_of_sample_budget f_orders N (V * E) B L K lift frame
    hB hBL hVE hK hbud
  have hsplit := prescribedQuotient_nonzero_and_split f_orders N (V * E) lift hVE
  exact .andI hpair.andE₁ (.andI hpair.andE₂ (under_frame_of_gramCross hK hsplit.andE₁ hpair.andE₂))

/-- End-to-end `PRAModel` theorem replacing the centered `est` hypothesis in
`gramCross_prescribedQuotient_of_centered_general` by a mesh-free scalar near bound
together with the mesh-transfer and level-slack balance hypotheses. -/
theorem gramCross_prescribedQuotient_of_scalar_near_general {M : PRAModel} {pt : M.V}
    (f_orders : ZT 2)
    (r v K V D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N : PTm 1)
    (q Z H_mesh C U_den X_amt Y_amt gp gn E_err e_err T W w R_slack d A_log : PTm 1)
    (principalBody selectionBody chargeRow lossBody : PTm 2)
    (lift frame : ZT 1)
    (hD : le one D ∈ theory M pt)
    (hB : le one B ∈ theory M pt) (hBL : le (B * N) L ∈ theory M pt)
    (hVE : le one (V * E) ∈ theory M pt) (hK : le one K ∈ theory M pt)
    (hr1 : le one r ∈ theory M pt) (h56 : le (num 5 * v) (num 6 * r) ∈ theory M pt)
    (pos : le one (P * fact L) ∈ theory M pt)
    (unit : le one (V * P * E * f * a) ∈ theory M pt)
    (power : (P ≐ k * S) ∈ theory M pt)
    (count : le c f ∈ theory M pt) (width : le (m * b) a ∈ theory M pt)
    (hell : lt ell N ∈ theory M pt)
    (paid_end : endpointsPaidGeneral D r P k m principalBody selectionBody lossBody B L N ∈ theory M pt)
    (hrows : ∀ p : PTm 1, lt p N ∈ theory M pt →
      (prime p ⟶ zle (ZT.ofNat D * f_orders.subst ![p, var 0] +
          ZT.ofNat (inst2 (discountRowGeneral D r v P k R_rank t_steps ell a_level
            chargeRow lossBody) p (var 0)))
        (ZT.ofNat (inst2 (allowanceRowGeneral D r P k m
          principalBody selectionBody) p (var 0)))) ∈ theory M pt)
    (pos_qZ : le one (q * Z) ∈ theory M pt)
    (hV : le one V ∈ theory M pt)
    (scale : (K * b ≐ H_mesh * (q * Z) * S * C * U_den) ∈ theory M pt)
    (ht : (T ≐ C * (m * U_den) * X_amt) ∈ theory M pt)
    (hw : (W ≐ C * (m * U_den) * Y_amt) ∈ theory M pt)
    (hloss : (w ≐ C * E_err) ∈ theory M pt)
    (mesh_rev : le (V * fact L * Y_amt + V * H_mesh * gp)
      (V * fact L * X_amt + V * H_mesh * gn + e_err) ∈ theory M pt)
    (paid_err : le (num 3 * (m * U_den) * e_err) (V * fact L * E_err) ∈ theory M pt)
    (count_eq : (f ≐ c * q) ∈ theory M pt)
    (balance :
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      (q * Z * (S * c * m * H) + S * Z * R_slack + E * m * b * gp ≐
        q * Z * (S * c * E * a * l + E * m * X) + E * m * b * gn +
          E * S * a * Z * (m * d + num 32 * f * A_log)) ∈ theory M pt)
    (room : le R_slack (f * E * a * (num 4 * fact L + num 32 * A_log)) ∈ theory M pt)
    (scalar :
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (num 3 * (V * D * P * fact L * r) * T + (V * D * P * fact L * r) * w)
        (num 3 * (V * D * P * fact L * r) * W +
          num 3 * allowanceGeneral r v K V D (fact L) P m a f G Q δ) ∈ theory M pt)
    (upper : zle
      (ZT.ofNat (fact L) * (lift + ZT.ofNat one + ZT.ofNat ((P * m * v) * E * G * Q)))
      (ZT.ofNat (V * (P * m * v) * k * J +
        fact L * (num 5 * (P * m * v) * V * E * (f * b) + num 4))) ∈ theory M pt)
    (lower : zle
      (ZT.ofNat (P * K) *
        (ZT.ofNat (r * m * c * H + v * m * k * J + r * E * (num 16 * f * a * fact L)) -
          ZT.ofNat (r * E * a * c * l)))
      (ZT.ofNat (E * fact L) * (frame - ZT.ofNat one)) ∈ theory M pt) :
    let g := prescribedQuotient f_orders N (V * E) lift
    (under (zabs (numeratorOf g)) (denominatorOf g) K (frame - ZT.ofNat one) ⋏
      gramCrossComparison g K frame ⋏
      under (zabs (numeratorOf g)) (denominatorOf g) K frame) ∈ theory M pt := by
  have hest :
      let X := ap2 (sumF (principalBody * column B L)) N (var 0)
      let δ := retainedDiscountGeneral D r v P k R_rank t_steps ell a_level
        chargeRow lossBody (column B L) N
      le (K * (V * D * P * fact L * r) * (S * c * E * a * l + E * m * X))
        (K * (V * D * P * fact L * r) * S * c * (m * H + num 4 * E * a * fact L) +
          E * S * fact L * allowanceGeneral r v K V D (fact L) P m a f G Q δ) ∈ theory M pt := by
    ipra_derive [pos_qZ, hV, scale, ht, hw, hloss, mesh_rev, paid_err, count_eq, balance, room, scalar]
    exact centered_est_of_scalar_near_general
      pos_qZ hV scale ht hw hloss mesh_rev paid_err count_eq balance room scalar
  exact gramCross_prescribedQuotient_of_centered_general f_orders
    r v K V D P S E k c m a b f G Q H J l R_rank t_steps ell a_level B L N
    principalBody selectionBody chargeRow lossBody lift frame
    hD hB hBL hVE hK hr1 h56 pos unit power count width hell paid_end hrows hest upper lower

#print axioms subst_ceilingLift
#print axioms subst_gramCrossComparison
#print axioms ceilingLift_nonzero
#print axioms prescribedQuotient_nonzero_and_split
#print axioms under_and_gramCross_of_sample_budget
#print axioms under_frame_of_gramCross
#print axioms signedBlockPrice_estimate_of_gramCross
#print axioms centered_est_of_scalar_near_general
#print axioms gramCross_prescribedQuotient_of_centered_general
#print axioms gramCross_prescribedQuotient_of_scalar_near_general

end LeanProofs.IPRA.Analysis.GeneralRankPrescribedQuotientComparison
