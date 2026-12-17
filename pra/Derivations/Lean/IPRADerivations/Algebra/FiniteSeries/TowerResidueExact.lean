import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit

/-! # Exactness of the residue sequence of the tower packet

For the tower packet `𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)`, `X = f₀(Y)`, and the
residue map `ρ` of `tower_residue_hom` onto `(ℤ/p)[y]/(f₀(y)^I)`:

* `tower_residue_power_zero`: `ρ(X^I · e) = 0` for every `e`;
* `tower_residue_shift`: `ρ(b + X^I · e)` is the reduced vector of `ρ(b)`;
* `tower_residue_section`: `ρ(b(Y))` is the reduced vector of `b`, for every
  sequence of numbers `b` of length `G = I·a`, so `ρ` is onto.

With `tower_kernel_lift` this is the exact sequence
`0 → (X^I) → 𝒜′ → k[X]/(X^I) → 0`: the kernel of `ρ` is exactly the ideal
`(X^I)`. The hypothesis `q − 1 ≡ p − 1` modulo `p` of the earlier statements
is not needed here; it follows from `p ∣ q` (`pred_rem_of_dvd`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation
  generator_relation_lt)
open MonicCoefficients (monic_unit_action monic_eval_self)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The residue map of the tower packet, with the two facts used below: it sends the
generator to the generator and `X = f₀(Y)` to `f₀(y)`. -/
theorem tower_residue_parameter (p q F G N A D I E a S T U0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x ⋏
      inst2 (composeBody projectBody packedEvalBody) (basis q F one) x ≐ basis p G one ⋏
      coeffPower p G r T (packedEval p G r T (basis p G one) (succ a) A) I ≐ coeffZero p G := by
  intro R r x
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hG1 := le_trans Common.one_le_two hG
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have hAp := scalar_image_vanish p q G N A a posp posq hd high
  have topp := scalar_image_top p q G r T N A a hp posq hd hG1 hr haN lead
  have hFG : Γ ⊢[PRAAx] G + E * a ≐ F :=
    (congrAdd hGI.eqSymm (.eqRefl (E * a))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] I * a + E * a ≐ (I + E) * a).eqTrans
        ((congrMul hIE (.eqRefl a)).eqTrans hFD))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) N :=
    lt_of_le_of_lt (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] succ G + E * a ≐ succ (G + E * a)).eqTrans (congrSucc hFG))
      (le_add_right (succ G) (E * a))) size
  have hom := tower_residue_hom p q F G N A D I E a S zero T U0 hp hq hd
    (pred_rem_of_dvd p q posp posq hd) hF hFD size hG hGI hIE hAp topp
  have gen := tower_residue_generator (Γ := Γ) p q F G r T hp hq hF hG hr
  have nil : Γ ⊢[PRAAx] coeffPower p G r T (packedEval p G r T (basis p G one) (succ a) A) I ≐
      coeffZero p G :=
    (coeff_power_congr p G r T
      (tower_eval_scalar p G r T (basis p G one) N A a hp hG1 hr hAp haN).eqSymm (.eqRefl I)).eqTrans
      (monic_substitution p G N A I a T (coeffZero p G) hp hG hGI sizeG hAp topp
        (Coefficients.scalar_zero_vec p G one))
  exact .andI hom (.andI gen nil)

/-- The residue map kills every multiple of `X^I`. -/
theorem tower_residue_power_zero (p q F G N A D I E a S T U0 e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
      (coeffMul q F R S (coeffPower q F R S X I) e) x ≐ coeffZero p G := by
  intro R r x X
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    hp hq hd hF hFD size hG hGI hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one) x ≐ basis p G one :=
    data.andE₂.andE₁
  have rX : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) X x ≐
      packedEval p G r T (basis p G one) (succ a) A :=
    (coeff_map_packed_eval _ q F R S p G r T x (basis q F one) (succ a) A posq posp hom).eqTrans
      (packed_eval_point_congr p G r T (succ a) A gen)
  have rXI : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffPower q F R S X I) x ≐
      coeffZero p G :=
    (coeff_map_power _ q F R S p G r T x X I hom).eqTrans
      ((coeff_power_congr p G r T rX (.eqRefl I)).eqTrans data.andE₂.andE₂)
  refine (coeff_map_mul _ q F R S p G r T x _ e hom).eqTrans ?_
  exact (mul_pair_congr p G r T rXI (.eqRefl _)).eqTrans (Coefficients.empty_left_product p G r T _)

/-- Adding a multiple of `X^I` does not change the residue. -/
theorem tower_residue_shift (p q F G N A D I E a S T U0 b e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (coeffAdd q F b (coeffMul q F R S (coeffPower q F R S X I) e)) x ≐
      coeffScale p G one (inst2 (composeBody projectBody packedEvalBody) b x) := by
  intro R r x X
  have posp := le_trans Common.one_le_two hp
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    hp hq hd hF hFD size hG hGI hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x := data.andE₁
  have zero' := tower_residue_power_zero p q F G N A D I E a S T U0 e
    hp hq hd hF hFD size hG hGI hIE haN lead high
  refine (coeff_map_add _ q F R S p G r T x b _ hom).eqTrans ?_
  refine (sum_congr p G (.eqRefl _) zero').eqTrans ?_
  exact (add_comm_vec p G _ _).eqTrans (coeff_zero_add_any p G _ posp)

/-- The residue map is onto: the element `b(Y)` has residue the reduced vector of `b`. -/
theorem tower_residue_section (p q F G N A D I E a S T U0 b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody)
        (packedEval q F R S (basis q F one) G b) x ≐ coeffScale p G one b := by
  intro R r x
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hr : Γ ⊢[PRAAx] lt r (pw p G) := generator_relation_lt p G _ posp
  have data := tower_residue_parameter p q F G N A D I E a S T U0
    hp hq hd hF hFD size hG hGI hIE haN lead high
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T x := data.andE₁
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (basis q F one) x ≐ basis p G one :=
    data.andE₂.andE₁
  refine (coeff_map_packed_eval _ q F R S p G r T x (basis q F one) G b posq posp hom).eqTrans ?_
  exact (packed_eval_point_congr p G r T G b gen).eqTrans (monic_eval_self p G r T b hp hG hr)

#print axioms tower_residue_parameter
#print axioms tower_residue_power_zero
#print axioms tower_residue_shift
#print axioms tower_residue_section

end LeanProofs.IPRA.Algebra.FiniteSeries
