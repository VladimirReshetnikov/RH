import IPRADerivations.Algebra.FiniteSeries.TowerSeparable
import IPRADerivations.Algebra.FiniteSeries.UnitLift
import IPRADerivations.Algebra.FiniteSeries.ParameterNilpotence

/-! # Units of the tower packet

An element of the tower packet `𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` is a unit as
soon as its image in the residue field `k = (ℤ/p)[y]/(f₀)` is one.

* `tower_unit_defect`: if `ρ(c)·ρ(w) = 1` in `k`, then `1 − c·w = X·b`, with
  `b` the cofactor of the kernel lift for `I = 1`.
* `tower_unit_lift`: for `q = p^k` and a scalar unit `U₀ = u·1`, the element
  `w·(1 + n + ⋯ + n^(Dk−1))`, `n = X·b`, is the inverse of `c`. The sum is
  finite because `X^(Dk) = (pU₀)^k = 0`.

`tower_separable` is `tower_unit_defect` for `c = f₀′(Y)`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the residues of `c` and `w` in the field `k` are inverse, then `1 − c·w` is a
multiple of `X = f₀(Y)`. -/
theorem tower_unit_defect (p q F N A D E a S T U0 V S₂ c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (inv :
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) c x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S c w)
    Γ ⊢[PRAAx] d ≐ coeffMul q F R S (packedEval q F R S (basis q F one) (succ a) A)
      (towerCofactor p q F R S S₂ N A a one E a V d) := by
  intro R d
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have hGI : Γ ⊢[PRAAx] one * a ≐ a := one_mul a
  have hpred := pred_rem_of_dvd p q posp posq hd
  have hAp := scalar_image_vanish p q a N A a posp posq hd high
  have topp := scalar_image_top p q a r T N A a hp posq hd ha1 hr haN lead
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p a r T x :=
    tower_residue_hom p q F a N A D one E a S zero T U0 hp hq hd hpred hF hFD size ha hGI hIE hAp topp
  have same : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffUnit q F R S) x ≐
      inst2 (composeBody projectBody packedEvalBody) (coeffMul q F R S c w) x :=
    hom.andE₂.andE₁.eqTrans (resid.eqSymm.eqTrans (coeff_map_mul _ q F R S p a r T x c w hom).eqSymm)
  have hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) d x ≐ coeffZero p a :=
    coeff_map_difference _ p q F R S a r T x _ _ hp hq hpred hF1 hR ha1 hr hom same
  have lift := tower_kernel_lift_monic p q F a N A D one E a S T U0 V S₂ d
    hp hq hd hpred hF hFD size ha hGI hIE haN lead high inv hz
  have redd : Γ ⊢[PRAAx] coeffScale q F one d ≐ d := coeff_add_reduced_any q F _ _ posq
  have pow1 : Γ ⊢[PRAAx] coeffPower q F R S (packedEval q F R S (basis q F one) (succ a) A) one ≐
      packedEval q F R S (basis q F one) (succ a) A :=
    (coeff_power_succ q F R S _ zero).eqTrans
      ((mul_pair_congr q F R S (coeff_power_zero q F R S _) (.eqRefl _)).eqTrans
        ((monic_unit_action q F R S _ hq hF1 hR).eqTrans
          (monic_eval_reduced q F R S (basis q F one) (succ a) A posq)))
  exact redd.eqSymm.eqTrans (lift.eqTrans (mul_pair_congr q F R S pow1 (.eqRefl _)))

/-- An element of the tower packet with a scalar unit whose residue in the field `k` is
invertible is a unit, with an explicit inverse. -/
theorem tower_unit_lift (p k F N A D E a S T u v S₂ c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) c x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let b := towerCofactor p q F R S S₂ N A a one E a (coeffScale q F v (basis q F zero))
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S c w))
    Γ ⊢[PRAAx] coeffMul q F R S c
      (coeffMul q F R S w (geometric q F R S (coeffMul q F R S X b) (D * k))) ≐ coeffUnit q F R S := by
  intro q U0 R X b
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have self : Γ ⊢[PRAAx] dvd q q :=
    LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le posq)
  have inv := monic_scalar_unit_inverse q F R S u v hq hF1 hR huv
  have d1 := tower_unit_defect p q F N A D E a S T U0 (coeffScale q F v (basis q F zero)) S₂ c w
    hp hq hd hF hFD size ha hIE haN lead high inv resid
  have defect := defect_of_difference q F R S c w (coeffMul q F R S X b) posq
    (unit_reduced q F R S hq hF1 hR) (one_product q F R S X b posq) d1
  have root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    tower_parameter_power p k F N A D a S U0 hq hF hFD size haN
      (scalar_image_vanish q q F N A a posq posq self high)
      (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
  have nilX := coeff_parameter_nilpotent p k F R S X D U0 hq hF1 hR root
  have nil : Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S X b) (D * k) ≐ coeffZero q F :=
    (coeff_power_product q F R S X b (D * k) hq hF1 hR).eqTrans
      ((mul_pair_congr q F R S nilX (.eqRefl _)).eqTrans (Coefficients.empty_left_product q F R S _))
  exact unit_lift q F R S c w (coeffMul q F R S X b) (D * k) hq hF1 hR defect nil

#print axioms tower_unit_defect
#print axioms tower_unit_lift

end LeanProofs.IPRA.Algebra.FiniteSeries
