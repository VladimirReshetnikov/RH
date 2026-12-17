import IPRADerivations.Algebra.FiniteSeries.TowerResidueExact
import IPRADerivations.Algebra.FiniteSeries.TowerUnitLift
import IPRADerivations.Algebra.FiniteSeries.UnitLiftTwoStep

/-! # The inverse of the unit of the tower relation

The tower packet `𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)`, `q = p^k`, is defined for any
vector `U₀`. The kernel lift needs an inverse `V` of `U₀` in `𝒜′`.

`tower_parameter_unit`: if the residue of `U₀` in the field
`k = (ℤ/p)[y]/(f₀)` is invertible, with inverse the residue of `w₀`, then `U₀`
is a unit of `𝒜′`, with an explicit inverse.

The kernel lift cannot be used here, since it assumes `V`. The general kernel
theorem `residue_kernel` gives `1 − U₀·w₀ = t(Y)·X + p·h(Y)` without it, and
`(t(Y)·X)^D = p·(t(Y)^D·U₀)` because `X^D = pU₀`; `unit_lift_two_step` then
inverts `U₀`. So a unit `U₀` that is not a scalar no longer needs its inverse
as a hypothesis: an inverse of its residue suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The unit `U₀` of the tower relation is invertible in the tower packet as soon as its
residue in the field `k` is. -/
theorem tower_parameter_unit (p k F N A D E a S T U0 S₂ w0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S U0 w0)
    let tY := packedEval q F R S Y (E * a) (scalarQuotient q S₂ N A a d (E * a))
    let H := packedEval q F R S Y a (residueCofactor p q S₂ N A a d (E * a))
    let m := coeffMul q F R S tY (packedEval q F R S Y (succ a) A)
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) (coeffMul q F R S (coeffPower q F R S tY D) U0)
    Γ ⊢[PRAAx] coeffMul q F R S U0
      (coeffMul q F R S (coeffMul q F R S w0 G) (geometric q F R S (coeffScale q F p h₂) k)) ≐
        coeffUnit q F R S := by
  intro q R Y d tY H m G h₂
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
  let X := packedEval q F R S Y (succ a) A
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero posq h12
  have self : Γ ⊢[PRAAx] dvd q q :=
    LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le posq)
  have hFa : Γ ⊢[PRAAx] a + E * a ≐ F :=
    (by ipra_ring : Γ ⊢[PRAAx] a + E * a ≐ (one + E) * a).eqTrans ((congrMul hIE (.eqRefl a)).eqTrans hFD)
  -- the residue map and the image of `1 − U₀·w₀`
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p a r T x := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) Y x ≐ basis p a one :=
    data.andE₂.andE₁
  let fy := packedEval p a r T (basis p a one) (succ a) A
  have pow1k : Γ ⊢[PRAAx] coeffPower p a r T fy one ≐ fy :=
    (coeff_power_succ p a r T fy zero).eqTrans
      ((mul_pair_congr p a r T (coeff_power_zero p a r T fy) (.eqRefl fy)).eqTrans
        ((monic_unit_action p a r T fy hp ha1 hr).eqTrans
          (monic_eval_reduced p a r T (basis p a one) (succ a) A posp)))
  have nil : Γ ⊢[PRAAx] fy ≐ coeffZero p a := pow1k.eqSymm.eqTrans data.andE₂.andE₂
  have same : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffUnit q F R S) x ≐
      inst2 (composeBody projectBody packedEvalBody) (coeffMul q F R S U0 w0) x :=
    hom.andE₂.andE₁.eqTrans (resid.eqSymm.eqTrans (coeff_map_mul _ q F R S p a r T x U0 w0 hom).eqSymm)
  have hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) d x ≐ coeffZero p a :=
    coeff_map_difference _ p q F R S a r T x _ _ hp hq (pred_rem_of_dvd p q posp posq hd)
      hF1 hR ha1 hr hom same
  -- `1 − U₀·w₀ = t(Y)·X + p·h(Y)`, without an inverse of `U₀`
  have hg := scalar_image_monic q q two (weightedRoot q zero zero) S₂ N A a hq posq self h12 hR₂ haN lead high
  have kern := residue_kernel (composeBody projectBody packedEvalBody) p q F R S a r T x S₂ N A (E * a) d
    hp hq hd hF hR ha hr hFa (le_of_lt size) hg hom gen nil hz
  have redd : Γ ⊢[PRAAx] coeffScale q F one d ≐ d := coeff_add_reduced_any q F _ _ posq
  have e1 : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F m (coeffScale q F p H)) (coeffMul q F R S U0 w0) ≐
      coeffUnit q F R S :=
    coeff_add_of_sub q F _ (coeffMul q F R S U0 w0) (coeffUnit q F R S) posq
      (one_product q F R S U0 w0 posq) (unit_reduced q F R S hq hF1 hR) (kern.eqSymm.eqTrans redd)
  -- `m^D` is a multiple of `p`
  have root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    tower_parameter_power p k F N A D a S U0 hq hF hFD size haN
      (scalar_image_vanish q q F N A a posq posq self high)
      (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
  have pm : Γ ⊢[PRAAx] coeffPower q F R S m D ≐
      coeffScale q F p (coeffMul q F R S (coeffPower q F R S tY D) U0) :=
    (coeff_power_product q F R S tY X D hq hF1 hR).eqTrans
      ((mul_pair_congr q F R S (.eqRefl _) root).eqTrans
        (coeff_scalar_right q F R S p (coeffPower q F R S tY D) U0 posq hF1))
  exact unit_lift_two_step q F R S U0 w0 m H p _ D k hq hF1 hR self e1 pm

#print axioms tower_parameter_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
