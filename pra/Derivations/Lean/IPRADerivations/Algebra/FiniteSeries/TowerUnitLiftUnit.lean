import IPRADerivations.Algebra.FiniteSeries.TowerUnitLiftLevel

/-! # Units of the tower packet, for any unit in the relation

The general lift at level `I = 1` gives an explicit inverse whenever the
residue of `c` is invertible in `k = (ℤ/p)[y]/(f₀)`.

For any `U₀` with inverse `V` in `𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀)`,
the element `w·(1 + n + ⋯ + n^(Dk−1))`, `n = X·b`, is the inverse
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
open MonicCoefficients (monic_unit_action)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [PackedMonicCoefficients] in
/-- The parameter evaluated in a monic packet is fixed by the coefficient unit. -/
theorem tower_parameter_power_one (q F R S a A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] coeffPower q F R S X one ≐ X := by
  let : UnitalCoefficients := ⟨monic_unit_action⟩
  exact coeff_power_one_of_red q F R S _ hq (le_trans Common.one_le_two hF) hR
    (monic_eval_reduced q F R S (basis q F one) (succ a) A (le_trans Common.one_le_two hq))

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
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) :=
    generator_relation_lt q F _ (le_trans Common.one_le_two hq)
  have pow1 : Γ ⊢[PRAAx] coeffPower q F R S X one ≐ X := tower_parameter_power_one q F R S a A hq hF hR
  ipra_rw [← pow1] using [subst_coeffMul,subst_geometric]
  exact tower_unit_lift_level p k F a N A D one E a S T U0 V S₂ c w
    hp hk hF hFD size ha (one_mul a) hIE (le_refl one) haN lead high inv resid

#print axioms tower_parameter_power_one
#print axioms tower_unit_lift_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
