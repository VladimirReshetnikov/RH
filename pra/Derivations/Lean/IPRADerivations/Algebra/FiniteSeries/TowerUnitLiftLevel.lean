import IPRADerivations.Algebra.FiniteSeries.TowerUnitLiftUnit

/-! # Units of the tower packet, from a residue at any level

`tower_unit_lift_unit` inverts an element of the tower packet
`𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀)` whose residue in the field
`k = (ℤ/p)[y]/(f₀)` is invertible. The same holds for the residue in
`𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` at any level `1 ≤ I ≤ D`:

* `tower_unit_defect_level`: if the residues of `c` and `w` in `𝒜̄` are
  inverse, then `1 − c·w = X^I·b`, with `b` the cofactor of the kernel lift;
* `tower_unit_lift_level`: the element `w·(1 + n + ⋯ + n^(Dk−1))`,
  `n = X^I·b`, is the inverse of `c`. The sum is finite because
  `X^(Dk) = (pU₀)^k = 0` and `Dk ≤ I·Dk`.

The level `I = 1` gives `tower_unit_defect` and `tower_unit_lift_unit` up to
the identification `X^1 = X`. -/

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

/-- If the residues of `c` and `w` in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` are inverse, then `1 − c·w` is a
multiple of `X^I`. -/
theorem tower_unit_defect_level (p q F G N A D I E a S T U0 V S₂ c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (inv :
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (resid :
      let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
      Γ ⊢[PRAAx] coeffMul p G r T (inst2 (composeBody projectBody packedEvalBody) c x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p G r T) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let d := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S c w)
    Γ ⊢[PRAAx] d ≐ coeffMul q F R S
      (coeffPower q F R S (packedEval q F R S (basis q F one) (succ a) A) I)
      (towerCofactor p q F R S S₂ N A a I E G V d) := by
  intro R d
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
  let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have hpred := pred_rem_of_dvd p q posp posq hd
  have hAp := scalar_image_vanish p q G N A a posp posq hd high
  have topp := scalar_image_top p q G r T N A a hp posq hd hG1 hr haN lead
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x :=
    tower_residue_hom p q F G N A D I E a S zero T U0 hp hq hd hpred hF hFD size hG hGI hIE hAp topp
  have same : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffUnit q F R S) x ≐
      inst2 (composeBody projectBody packedEvalBody) (coeffMul q F R S c w) x :=
    hom.andE₂.andE₁.eqTrans (resid.eqSymm.eqTrans (coeff_map_mul _ q F R S p G r T x c w hom).eqSymm)
  have hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) d x ≐ coeffZero p G :=
    coeff_map_difference _ p q F R S G r T x _ _ hp hq hpred hF1 hR hG1 hr hom same
  have lift := tower_kernel_lift_monic p q F G N A D I E a S T U0 V S₂ d
    hp hq hd hpred hF hFD size hG hGI hIE haN lead high inv hz
  have redd : Γ ⊢[PRAAx] coeffScale q F one d ≐ d := coeff_add_reduced_any q F _ _ posq
  exact redd.eqSymm.eqTrans lift

/-- An element of the tower packet whose residue in `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` is invertible is a
unit, with an explicit inverse. -/
theorem tower_unit_lift_level (p k F G N A D I E a S T U0 V S₂ c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (hI : Γ ⊢[PRAAx] le one I)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (resid :
      let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
      Γ ⊢[PRAAx] coeffMul p G r T (inst2 (composeBody projectBody packedEvalBody) c x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p G r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let b := towerCofactor p q F R S S₂ N A a I E G V
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S c w))
    Γ ⊢[PRAAx] coeffMul q F R S c
      (coeffMul q F R S w
        (geometric q F R S (coeffMul q F R S (coeffPower q F R S X I) b) (D * k))) ≐
        coeffUnit q F R S := by
  intro q R X b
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
  have d1 := tower_unit_defect_level p q F G N A D I E a S T U0 V S₂ c w
    hp hq hd hF hFD size hG hGI hIE haN lead high inv resid
  have factor := one_product q F R S (coeffPower q F R S X I) b posq
  have defect := defect_of_difference q F R S c w (coeffMul q F R S (coeffPower q F R S X I) b) posq
    (unit_reduced q F R S hq hF1 hR) factor d1
  have root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 :=
    tower_parameter_power p k F N A D a S U0 hq hF hFD size haN
      (scalar_image_vanish q q F N A a posq posq self high)
      (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
  have nilX := coeff_parameter_nilpotent p k F R S X D U0 hq hF1 hR root
  have bound : Γ ⊢[PRAAx] le (D * k) (I * (D * k)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (D * k) hI)
  have nil : Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S (coeffPower q F R S X I) b) (D * k) ≐
      coeffZero q F :=
    coeff_power_factor_zero q F R S X b _ I (D * k) (D * k) hq hF1 hR nilX factor bound
  exact unit_lift q F R S c w (coeffMul q F R S (coeffPower q F R S X I) b) (D * k) hq hF1 hR
    defect nil

#print axioms tower_unit_defect_level
#print axioms tower_unit_lift_level

end LeanProofs.IPRA.Algebra.FiniteSeries
