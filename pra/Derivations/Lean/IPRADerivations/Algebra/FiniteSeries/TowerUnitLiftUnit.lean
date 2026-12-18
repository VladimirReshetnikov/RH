import IPRADerivations.Algebra.FiniteSeries.TowerUnitLift

/-! # Units of the tower packet, for any unit in the relation

`tower_unit_lift` inverts an element of the tower packet
`𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀)` whose residue in the field
`k = (ℤ/p)[y]/(f₀)` is invertible, for a scalar unit `U₀ = u·1`. The scalar is
used only to supply the inverse `V` of `U₀` that the kernel lift needs.

`tower_unit_lift_unit` is the same statement for any `U₀` with a given inverse
`V` in `𝒜′`: the element `w·(1 + n + ⋯ + n^(Dk−1))`, `n = X·b`, is the inverse
of `c`, where `b` is the cofactor of the kernel lift for `I = 1` computed with
`V`. The sum is finite because `X^(Dk) = (pU₀)^k = 0`, which holds for every
`U₀`. With `tower_parameter_unit`, which constructs `V` from an inverse of the
residue of `U₀`, all hypotheses are on residues in `k`. -/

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

/-- An element of the tower packet whose residue in the field `k` is invertible is a unit, with
an explicit inverse, for any unit `U₀` of the relation with a given inverse `V`. -/
theorem tower_unit_lift_unit (p k F N A D E a S T U0 V S₂ c w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) c x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let b := towerCofactor p q F R S S₂ N A a one E a V
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S c w))
    Γ ⊢[PRAAx] coeffMul q F R S c
      (coeffMul q F R S w (geometric q F R S (coeffMul q F R S X b) (D * k))) ≐ coeffUnit q F R S := by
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
  have d1 := tower_unit_defect p q F N A D E a S T U0 V S₂ c w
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

#print axioms tower_unit_lift_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
