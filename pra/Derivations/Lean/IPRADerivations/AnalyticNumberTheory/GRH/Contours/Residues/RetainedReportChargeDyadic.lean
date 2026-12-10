import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation

/-! Bounds for the literal report harmonic charge at its original precision sixteen. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeDyadic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (positive_product)
open RationalHarmonicIntervalVariation (harmonic_increment)
open RetainedHorizontalReportCharge (chargeArgument upperNumerator denominator)
open RetainedLeftCommonCharge (chargeNumerator)
open OneSidedReportScaleTerms (reportHT reportLT)
open Products (fact)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem cell (d F k c : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) (hc : Γ ⊢[PRAAx] le (num 144) (c*k)) :
    Γ ⊢[PRAAx] le (num 144*S (succ k*d) F) (num 144*S (k*d) F+c*F) := by
  have kw := succ_mul (Γ := Γ) k d
  have hinc := harmonic_increment (succ k*d) (k*d) F (le_congr (.eqRefl _) kw.eqSymm (le_add_right _ _))
  have row : Γ ⊢[PRAAx] le (k*S (succ k*d) F) (k*S (k*d) F+F) :=
    Common.mul_cancel_le hd (by ipra_le sl hinc with 𝔞 F * natEq ((congrMonus kw (.eqRefl _)).eqTrans (add_monus' _ _)))
  exact Common.mul_cancel_le hk (by ipra_le 144 * sl row + 𝔞 F * sl hc)

private theorem doubling_at_multiple_of_eight (d F : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (num 144*S (num 16*d) F) (num 144*S (num 8*d) F+num 108*F) := by
  have c (k k1 m : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le (num 144) (m*k))
      (he : succ k = k1) : Γ ⊢[PRAAx] le (num 144*S (k1*d) F) (num 144*S (k*d) F+m*F) :=
    he ▸ cell d F k m hd hk hm
  ipra_le sl (c (num 8) (num 9) (num 18) (by ipra_le 7) (by ipra_le 0) rfl) +
    sl (c (num 9) (num 10) (num 16) (by ipra_le 8) (by ipra_le 0) rfl) +
    sl (c (num 10) (num 11) (num 15) (by ipra_le 9) (by ipra_le 6) rfl) +
    sl (c (num 11) (num 12) (num 14) (by ipra_le 10) (by ipra_le 10) rfl) +
    sl (c (num 12) (num 13) (num 12) (by ipra_le 11) (by ipra_le 0) rfl) +
    sl (c (num 13) (num 14) (num 12) (by ipra_le 12) (by ipra_le 12) rfl) +
    sl (c (num 14) (num 15) (num 11) (by ipra_le 13) (by ipra_le 10) rfl) +
    sl (c (num 15) (num 16) (num 10) (by ipra_le 14) (by ipra_le 6) rfl)

private def law (r F : PTm n) : Fm PTm n := le (num 144*S (num 16*unit r) F)
  (num 144*S (num 16) F+(num 108*r)*F)

ipra_subst law [subst_unit,subst_ap2]

/-- At the exact report mesh, a dyadic harmonic interval costs at most three quarters per doubling. -/
theorem native_charge_dyadic_interval (r F : PTm n) :
    Γ ⊢[PRAAx] le (num 144*S (num 16*unit r) F) (num 144*S (num 16) F+(num 108*r)*F) := by
  change Γ ⊢[PRAAx] law r F
  let s (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (law (var 0) (s F)) := by
    ipra_qfind (le_QF _ _) [subst_law]
    · unfold law
      exact le_congr (congrMul (.eqRefl _) (congrAp2 (sumF hB)
        ((congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _)).eqSymm (.eqRefl _)))
        (by ipra_ring) (le_refl _)
    · let Δ := law (var 0) (s F) :: Γ.map Fm.shift
      let j : PTm (n+1) := var 0
      let d := two*unit j
      have hd : Δ ⊢[PRAAx] le one d := positive_product _ _ (Common.one_le_succ one) (unit_positive j)
      have lhs : Δ ⊢[PRAAx] num 16*d ≐ num 16*unit (succ j) :=
        (by dsimp only [d]; ipra_ring : Δ ⊢[PRAAx] num 16*d ≐ num 16*(unit j*two)).eqTrans
          (congrMul (.eqRefl _) (pw_succ two j).eqSymm)
      have rhs : Δ ⊢[PRAAx] num 8*d ≐ num 16*unit j := by dsimp only [d]; ipra_ring
      have step := le_congr (congrMul (.eqRefl _) (congrAp2 (sumF hB) lhs (.eqRefl _)))
        (congrAdd (congrMul (.eqRefl _) (congrAp2 (sumF hB) rhs (.eqRefl _))) (.eqRefl _))
        (doubling_at_multiple_of_eight d (s F) hd)
      have ih : Δ ⊢[PRAAx] law j (s F) := Prf.hyp0
      have done : Δ ⊢[PRAAx] law (succ j) (s F) := by
        unfold law at ih ⊢
        exact le_trans step (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (num 108*s F) ih))
      simpa only [s,subst_repl_shift] using done
  ipra_simpa_inst [s,subst_law] using all.allE r

/-- The rounded precision-sixteen charge stays below its base-two envelope at the literal report mesh. -/
theorem rounded_charge_dyadic_bound (q j r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] le (chargeArgument q j) (unit r)) :
    Γ ⊢[PRAAx] le (chargeNumerator q j) (num 12*r+two) := by
  let N := chargeArgument q j; let Q := (num 16 : PTm n); let F := fact (Q*N)
  let a := S (Q*N) F; let b := S Q F; let d := monus a b
  let U := upperNumerator q j Q; let D := denominator q j Q; let v := quo (Q*U) D
  have hp : Γ ⊢[PRAAx] le one Q := Common.one_le_succ (num 15)
  have hb : Γ ⊢[PRAAx] le one (j+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have hn : Γ ⊢[PRAAx] le one N := positive_product _ _ (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 1599)) hq) hb) hb
  have mono : Γ ⊢[PRAAx] le b a := S_mono F
    (le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hn))
  have ceil : Γ ⊢[PRAAx] le (num 144*a) (num 144*b+(num 108*r)*F) :=
    le_trans (mul_le_mul_left (num 144) (S_mono F (mul_le_mul_left Q hr)))
      (native_charge_dyadic_interval r F)
  have upper : Γ ⊢[PRAAx] le U ((num 12*r+one)*F) :=
    Common.mul_cancel_le (Common.one_le_succ (num 8)) (by
      change Γ ⊢[PRAAx] le (num 9*(num 16*d+F)) (num 9*((num 12*r+one)*F))
      ipra_le sl ceil with 144 * natEq (eq_add_of_le mono))
  have dPos : Γ ⊢[PRAAx] le one D := RetainedHorizontalReportCharge.denominator_positive q j Q hp
  have dv : Γ ⊢[PRAAx] le v (num 12*r+one) := Common.mul_cancel_le dPos (by
    have hq' : Γ ⊢[PRAAx] le (D*v) (Q*U) := Division.mul_quo_le (Common.pos_of_one_le dPos)
    have hD : Γ ⊢[PRAAx] D ≐ Q*F := .eqRefl _
    ipra_le 𝔞 Q * sl upper + sl hq' with 𝔞 (num 12*r+one) * natEq hD)
  exact le_congr (.eqRefl _) (by ipra_ring) (Order.succ_le_succ dv)

/-- The literal rounded charge at the smoothing transition is at most `3*T+1/8`. -/
theorem transition_charge_at_report_clock (q n₀ y : PTm n) (hn : Γ ⊢[PRAAx] le (num 100) n₀)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀) :
    let h := reportHT y
    let T := reportLT n₀
    Γ ⊢[PRAAx] le (chargeNumerator q h) (num 48*T+two) := by
  intro h T
  let t := isqrt y
  have ht : Γ ⊢[PRAAx] le (num 10) t := Isqrt.le_of_sq_le (by ipra_le sl hy)
  have hh : Γ ⊢[PRAAx] le h (t+one) :=
    add_le_add_left t (GaussianRationalMonicReconstruction.monus_le_left _ _)
  have side : Γ ⊢[PRAAx] le (h+num 8) (two*t) := by ipra_le sl hh + sl ht + 1
  have hsquare : Γ ⊢[PRAAx] le ((h+num 8)*(h+num 8)) (num 8*n₀) := by
    ipra_le sl (sq_le_sq side) + 4 * sl (isqrt_le y) + 4 * sl hyn
  have pow4 : Γ ⊢[PRAAx] pw (two*n₀) (num 4) ≐ ((two*n₀)*(two*n₀))*((two*n₀)*(two*n₀)) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans ((pw_pow (two*n₀) two two).eqSymm.eqTrans
      ((congrAp2 powF (.eqRefl _) (Common.pw_two _)).eqTrans (Common.pw_two _)))
  have compare : Γ ⊢[PRAAx] le (chargeArgument q h) (pw (two*n₀) (num 4)) := by
    dsimp only [chargeArgument]
    ipra_le 1600*𝔞 q*sl hsquare + 12800*𝔞 n₀*sl hqn + 16*𝔞 n₀*𝔞 n₀*sl (sq_le_sq hn) +
      147200*𝔞 n₀*𝔞 n₀ with natEq pow4
  have positive : Γ ⊢[PRAAx] le (two*n₀) (unit T) :=
    le_trans (by ipra_le sl (Common.le_add_monus (two*n₀) one) + 1) (GaussianRootSchedule.binary_length_correct _).andE₁
  have budget : Γ ⊢[PRAAx] le (chargeArgument q h) (unit (num 4*T)) :=
    le_trans compare (le_congr (.eqRefl _)
      ((pw_pow two T (num 4)).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl _))) (pw_le_pw (num 4) positive))
  exact le_congr (.eqRefl _) (by ipra_ring) (rounded_charge_dyadic_bound q h (num 4*T) hq budget)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeDyadic
