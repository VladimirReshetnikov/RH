import IPRADerivations.Algebra.FiniteSeries.TowerSeparable
import IPRADerivations.Algebra.FiniteSeries.TowerResidueExact

/-! # The embedding of `E` into the tower packet is a section of the residue field

Let `W` be the exact root of `f₀` in the tower packet
`𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pu)`, `q = p^k`, given by `tower_root_separable`,
and let `ρ` be the residue map onto the field `k = (ℤ/p)[y]/(f₀)` (`I = 1`).

* `tower_root_residue`: `ρ(W) = y`, because `W = Y + X·C` and `ρ(X) = 0`.
* `tower_inclusion_residue`: `ρ(e(W))` is the reduced vector of `e` modulo
  `p`, for every sequence of numbers `e` of length `a`.

So the composite `E → 𝒜′ → k` of the embedding `w ↦ W` with the residue map is
the reduction of coefficients modulo `p`: the embedding of `E` lifts the
residue field. -/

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
open MonicCoefficients (monic_unit_action monic_eval_self)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The root `W` of `f₀` in the tower packet reduces to the generator of the residue field. -/
theorem tower_root_residue (p k F N A D E a S T u v S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) W x ≐ basis p a one := by
  intro q U0 R u0 W r x
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  let X := packedEval q F R S (basis q F one) (succ a) A
  have root := tower_root_separable p k F N A D E a S T u v S₂ s
    hp hk hF hFD size ha hIE haN lead high huv sepk
  have rootEq := root.andE₂.andE₂.andE₂.andE₂
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one) x ≐ basis p a one :=
    data.andE₂.andE₁
  have pow1 : Γ ⊢[PRAAx] coeffPower q F R S X one ≐ X :=
    (coeff_power_succ q F R S X zero).eqTrans
      ((mul_pair_congr q F R S (coeff_power_zero q F R S X) (.eqRefl X)).eqTrans
        ((monic_unit_action q F R S X hq hF1 hR).eqTrans
          (monic_eval_reduced q F R S (basis q F one) (succ a) A posq)))
  refine (congrInst2 _ rootEq (.eqRefl x)).eqTrans ?_
  refine (congrInst2 _ (sum_congr q F (.eqRefl (basis q F one))
    (mul_pair_congr q F R S pow1.eqSymm (.eqRefl _))) (.eqRefl x)).eqTrans ?_
  refine (tower_residue_shift p q F a N A D one E a S T U0 (basis q F one) _
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high).eqTrans ?_
  exact (scalar_right_congr p a one gen).eqTrans (generator_reduced p a r T hp ha hr)

/-- The composite of the embedding of `E` with the residue map is the reduction of
coefficients modulo `p`. -/
theorem tower_inclusion_residue (p k F N A D E a S T u v S₂ s e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let u0 := packedEval q F R S (basis q F one) a s
    let W := newtonRoot q F R S (succ a) A (basis q F one) u0 (D * k)
    let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
    let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (packedEval q F R S W a e) x ≐
      coeffScale p a one e := by
  intro q U0 R u0 W r x
  have posp := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have data := tower_residue_parameter p q F a N A D one E a S T U0
    hp hq hd hF hFD size ha (one_mul a) hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p a r T x := data.andE₁
  have rW := tower_root_residue p k F N A D E a S T u v S₂ s
    hp hk hF hFD size ha hIE haN lead high huv sepk
  refine (coeff_map_packed_eval _ q F R S p a r T x W a e posq posp hom).eqTrans ?_
  exact (packed_eval_point_congr p a r T a e rW).eqTrans (monic_eval_self p a r T e hp ha hr)

#print axioms tower_root_residue
#print axioms tower_inclusion_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
