import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# A lower bound of `s − v` from the real part of `v/s`

For Gaussian rationals `s`, `v` and `ρ` with `s·ρ = 1`:

    `|s − v| = |s|·|1 − v·ρ| ≥ |s|·(1 − Re (v·ρ))`,

so an UPPER bound of the real part of `v/s` gives a LOWER bound of `|s − v|`. In the margin step
`s = S(x)`, `v = h·S'(x)`: the real part of `h·S'(x)/S(x)` bounded above by `Gn/Gd ≤ 1` keeps the
linear prediction `S(x) − h·S'(x)` at least `(1 − Gn/Gd)·|S(x)|`.

`upper a b A B` is `a ≤ b + A/B` for rational codes (`RationalValueBounds.upper`), `lower q A B` is
`|q| ≥ A/B` (`GaussianRationalLowerBounds.lower`), `fstT q` is the real part of `q`.

* `gap_above_of_representation`: a rational code with a representation `a/D` and
  `a·F·K = e·D·K + t`, `t` natural, is at least `e/F` (`BoxRightmostGap.gapAbove`).
* `one_minus_gap`, `one_minus_lower`: `Re w ≤ Gn/Gd` and `Gn ≤ Gd` give
  `Re (1 − w) ≥ (Gd − Gn)/Gd` and `|1 − w| ≥ (Gd − Gn)/Gd`.
* `linear_margin`: `s·ρ = 1`, `|s| ≥ m/D` and `Re (v·ρ) ≤ Gn/Gd ≤ 1` give
  `|s − v| ≥ m·(Gd − Gn)/(D·Gd)`.
* `linear_margin_reciprocal`: the same with `ρ = 1/s` (the reciprocal program), for every `m`
  (for `m = 0` the conclusion is empty).
* `lower_minus`: `|r| ≥ A/B` and `|r − t| ≤ E/K` (`E ≥ 1`) give `|t| ≥ (A·K − E·B)/(B·K)`, the
  numerator a truncated difference.
* `margin_after_error`: the two together: if moreover `|t − (s − v)| ≤ E/K`, then

      `|t| ≥ (m·(Gd − Gn)·K − E·D·Gd)/(D·Gd·K)`.

Not proved here: nothing beyond the displayed hypotheses. The upper bound of the real part is an
input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepLower

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper)
open ComplexLogarithmRemainder (scale oneCode)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMetric (qsub bounded distanceBounded qsub_represents)
open GaussianRationalReciprocal (qone reciprocal qone_represents_scaled)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_congr product_lower reciprocal_identity_of_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_symmetric)
open BoxRightmostGap (gapAbove gap_abs_of_above lower_of_real_gap)
open JoinNoGoOrder (lower_mono lower_zero)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The natural witness of an inequality. -/
theorem le_witness {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : ∃ t : PTm n, 𝔞 a + 𝔞 t = 𝔞 b := by
  refine ⟨monus b a, ?_⟩
  have e := natEq (eq_add_of_le h)
  simp only [Q.mk_add, map_add] at e
  exact e.symm

/-- A rational code `c = a/D` with `a·F·K = e·D·K + t` (`t` natural, `K ≥ 1`) is at least `e/F`. -/
theorem gap_above_of_representation (c : PTm n) (a : ZT n) (D e F K t : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K)
    (hc : Γ ⊢[PRAAx] RationalArithmetic.represents c a D)
    (h : ZT.toZ Γ a * 𝔞 F * 𝔞 K = 𝔞 e * 𝔞 D * 𝔞 K + 𝔞 t) : Γ ⊢[PRAAx] gapAbove c e F := by
  have ec := ZT.toZ_eq hc
  refine Common.mul_cancel_le (Common.one_le_mul _ _ hD hK) ?_
  show Γ ⊢[PRAAx] le ((D*K) * (e * denominatorOf c + F * (numeratorOf c).neg))
    ((D*K) * (F * (numeratorOf c).pos))
  refine le_of_eq_add (d := denominatorOf c * t) ?_
  apply deriveNat
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ec
  rw [toZ_def (numeratorOf c)] at ec
  simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
  linear_combination (-(𝔞 K * 𝔞 F)) * ec + 𝔞 (denominatorOf c) * h

/-- `Re w ≤ Gn/Gd` and `Gn ≤ Gd` give `Re (1 − w) ≥ (Gd − Gn)/Gd`. -/
theorem one_minus_gap (w Gn Gd : PTm n) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (h : Γ ⊢[PRAAx] upper (fstT w) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] gapAbove (fstT (qsub qone w)) (monus Gd Gn) Gd := by
  have h' : Γ ⊢[PRAAx] le
      (Gd * ((numeratorOf (fstT w)).pos * denominatorOf (fstT (qzero : PTm n)) +
        (numeratorOf (fstT (qzero : PTm n))).neg * denominatorOf (fstT w)))
      (Gd * ((numeratorOf (fstT (qzero : PTm n))).pos * denominatorOf (fstT w) +
        (numeratorOf (fstT w)).neg * denominatorOf (fstT (qzero : PTm n))) +
        Gn * denominatorOf (fstT w) * denominatorOf (fstT (qzero : PTm n))) := h
  obtain ⟨s, hs⟩ := le_witness h'
  have hg := natEq (eq_add_of_le hG)
  have z0 := ZT.toZ_eq (RationalGaussianRealPart.real_zero_represents (Γ := Γ) (one : PTm n))
  have rep : Γ ⊢[PRAAx] GaussianRationalHorner.represents (qsub qone w)
      (GaussianRootAlgebra.sub (scale (rawDen w) oneCode) (rawGaussian w)) (rawDen w) :=
    qsub_represents _ _ _ _ _ (raw_den_positive w) (qone_represents_scaled (rawDen w))
      (raw_represents w)
  refine gap_above_of_representation _ _ (rawDen w) _ _ (denominatorOf (fstT (qzero : PTm n)))
    (denominatorOf (sndT w) * s) (raw_den_positive w) (RationalArgmin.denominator_positive _)
    rep.andE₁ ?_
  simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one,
    rawGaussian, rawDen, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_mul, map_mul, Q.mk_add, map_add, Q.mk_zero, map_zero, Q.mk_one, map_one] at hs hg z0 ⊢
  rw [toZ_def (numeratorOf (fstT w))]
  rw [toZ_def (numeratorOf (fstT (qzero : PTm n)))] at z0
  linear_combination (-(𝔞 (denominatorOf (sndT w)))) * hs +
    (𝔞 (denominatorOf (fstT w)) * 𝔞 (denominatorOf (sndT w)) *
      𝔞 (denominatorOf (fstT (qzero : PTm n)))) * hg +
    (𝔞 (denominatorOf (sndT w)) * 𝔞 Gd * 𝔞 (denominatorOf (fstT w))) * z0

/-- `Re w ≤ Gn/Gd` and `Gn ≤ Gd` give `|1 − w| ≥ (Gd − Gn)/Gd`. -/
theorem one_minus_lower (w Gn Gd : PTm n) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hG : Γ ⊢[PRAAx] le Gn Gd)
    (h : Γ ⊢[PRAAx] upper (fstT w) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (qsub qone w) (monus Gd Gn) Gd :=
  lower_of_real_gap _ _ _ hGd (gap_abs_of_above _ _ _ (one_minus_gap w Gn Gd hG h))

/-- **The linear prediction keeps the margin.** If `s·ρ = 1`, `|s| ≥ m/D` and
`Re (v·ρ) ≤ Gn/Gd ≤ 1`, then `|s − v| ≥ m·(Gd − Gn)/(D·Gd)`. -/
theorem linear_margin (s v ρ m D Gn Gd : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (unit : Γ ⊢[PRAAx] qmul s ρ ≐ qone) (low : Γ ⊢[PRAAx] lower s m D)
    (logb : Γ ⊢[PRAAx] upper (fstT (qmul v ρ)) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (qsub s v) (m * monus Gd Gn) (D*Gd) := by
  have id : Γ ⊢[PRAAx] qmul s (qsub qone (qmul v ρ)) ≐ qsub s v := by
    ipra_gauss_eq with [unit]
  exact lower_congr id (.eqRefl _) (.eqRefl _)
    (product_lower s _ m D (monus Gd Gn) Gd hD hGd low (one_minus_lower _ Gn Gd hGd hG logb))

/-- The same with the reciprocal program, for every numerator `m` of the margin. -/
theorem linear_margin_reciprocal (s v m D Gn Gd : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (low : Γ ⊢[PRAAx] lower s m D)
    (logb : Γ ⊢[PRAAx] upper (fstT (qmul v (reciprocal s))) (fstT (qzero : PTm n)) Gn Gd) :
    Γ ⊢[PRAAx] lower (qsub s v) (m * monus Gd Gn) (D*Gd) := by
  have hDG : Γ ⊢[PRAAx] le one (D*Gd) := Common.one_le_mul _ _ hD hGd
  refine .orE (zero_or_succ m) ?_ ?_
  · have h0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero := Prf.hyp0
    exact lower_congr (.eqRefl _)
      ((zero_mul (monus Gd Gn)).eqSymm.eqTrans (congrMul h0.eqSymm (.eqRefl _))) (.eqRefl _)
      (lower_zero (qsub s v) (D*Gd) hDG.wk)
  · have hm : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] le one m :=
      Common.one_le_of_pos Prf.hyp0
    exact linear_margin s v (reciprocal s) m D Gn Gd hD.wk hGd.wk hG.wk
      (reciprocal_identity_of_lower s m D hm hD.wk low.wk) low.wk logb.wk

/-- **Subtracting an error from a margin.** `|r| ≥ A/B` and `|r − t| ≤ E/K` give
`|t| ≥ (A·K − E·B)/(B·K)`. -/
theorem lower_minus (r t A B E K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hK : Γ ⊢[PRAAx] le one K) (hE : Γ ⊢[PRAAx] le one E)
    (low : Γ ⊢[PRAAx] lower r A B) (herr : Γ ⊢[PRAAx] distanceBounded r t E K) :
    Γ ⊢[PRAAx] lower t (monus (A*K) (E*B)) (B*K) := by
  have hBK : Γ ⊢[PRAAx] le one (B*K) := Common.one_le_mul _ _ hB hK
  refine .orE (le_total (E*B) (A*K)) ?_ ?_
  · have hle : (le (E*B) (A*K) :: Γ) ⊢[PRAAx] le (E*B) (A*K) := Prf.hyp0
    have e : (le (E*B) (A*K) :: Γ) ⊢[PRAAx] A*K ≐ monus (A*K) (E*B) + E*B :=
      (eq_add_of_le hle).eqTrans (add_comm _ _)
    have href : (le (E*B) (A*K) :: Γ) ⊢[PRAAx] lower r (monus (A*K) (E*B) + E*B) (B*K) :=
      lower_congr (.eqRefl _) e (.eqRefl _)
        (lower_mono r A B (A*K) (B*K) hB.wk hBK.wk low.wk (le_of_eq_add (d := zero) (by ipra_ring)))
    have herr' : (le (E*B) (A*K) :: Γ) ⊢[PRAAx] distanceBounded r t (E*B) (B*K) :=
      bounded_radius_mono _ E K (E*B) (B*K) hK.wk hBK.wk
        (le_of_eq_add (d := zero) (by ipra_ring)) herr.wk
    exact lower_after_error r t (monus (A*K) (E*B)) (E*B) (B*K)
      (Common.one_le_mul _ _ hE.wk hB.wk) hBK.wk href herr'
  · have h0 : (le (A*K) (E*B) :: Γ) ⊢[PRAAx] monus (A*K) (E*B) ≐ zero := Prf.hyp0
    exact lower_congr (.eqRefl _) h0.eqSymm (.eqRefl _) (lower_zero t (B*K) hBK.wk)

/-- **The margin after a step, abstractly.** If `|s| ≥ m/D`, `Re (v/s) ≤ Gn/Gd ≤ 1` and
`|t − (s − v)| ≤ E/K`, then `|t| ≥ (m·(Gd − Gn)·K − E·D·Gd)/(D·Gd·K)`. -/
theorem margin_after_error (s v t m D Gn Gd E K : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hGd : Γ ⊢[PRAAx] le one Gd) (hG : Γ ⊢[PRAAx] le Gn Gd)
    (hK : Γ ⊢[PRAAx] le one K) (hE : Γ ⊢[PRAAx] le one E)
    (low : Γ ⊢[PRAAx] lower s m D)
    (logb : Γ ⊢[PRAAx] upper (fstT (qmul v (reciprocal s))) (fstT (qzero : PTm n)) Gn Gd)
    (herr : Γ ⊢[PRAAx] distanceBounded t (qsub s v) E K) :
    Γ ⊢[PRAAx] lower t (monus (m * monus Gd Gn * K) (E*(D*Gd))) (D*Gd*K) :=
  lower_minus (qsub s v) t (m * monus Gd Gn) (D*Gd) E K (Common.one_le_mul _ _ hD hGd) hK hE
    (linear_margin_reciprocal s v m D Gn Gd hD hGd hG low logb)
    (distance_symmetric _ _ E K hK herr)

#print axioms one_minus_lower
#print axioms linear_margin_reciprocal
#print axioms lower_minus
#print axioms margin_after_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepLower
