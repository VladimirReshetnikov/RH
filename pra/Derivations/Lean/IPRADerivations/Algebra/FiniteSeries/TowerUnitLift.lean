import IPRADerivations.Algebra.FiniteSeries.TowerUnitLiftUnit

/-! # Units of the tower packet

An element of the tower packet `𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` is a unit as
soon as its image in the residue field `k = (ℤ/p)[y]/(f₀)` is one. We use the
general lift at `I = 1` and specialize `tower_unit_lift_unit` to scalar units.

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)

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
  have hR : Γ ⊢[PRAAx] lt R (pw q F) :=
    generator_relation_lt q F _ (le_trans Common.one_le_two hq)
  have lift := tower_unit_defect_level p q F a N A D one E a S T U0 V S₂ c w
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high inv resid
  exact lift.eqTrans (mul_pair_congr q F R S (tower_parameter_power_one q F R S a A hq hF hR) (.eqRefl _))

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
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have hR : Γ ⊢[PRAAx] lt R (pw q F) :=
    generator_relation_lt q F _ (le_trans Common.one_le_two hq)
  let V := coeffScale q F v (basis q F zero)
  have inv := monic_scalar_unit_inverse q F R S u v hq (le_trans Common.one_le_two hF) hR huv
  exact tower_unit_lift_unit p k F N A D E a S T U0 V S₂ c w
    hp hk hF hFD size ha hIE haN lead high inv resid

#print axioms tower_unit_defect
#print axioms tower_unit_lift

end LeanProofs.IPRA.Algebra.FiniteSeries
