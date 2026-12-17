import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit
import IPRADerivations.Algebra.FiniteSeries.TowerRoot
import IPRADerivations.Combinatorics.LegendreFact

/-! # The root lift of the tower packet from separability in the residue field

`tower_root` lifts the generator `Y` of the tower packet
`𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` to an exact root of `f₀` by Newton's
iteration. Its hypothesis is a pair `u₀, b₀` in `𝒜′` with

  `1 − f₀′(Y)·u₀ = f₀(Y)·b₀`.

`tower_separable` produces this pair from an inverse of `f₀′` in the residue
field `k = (ℤ/p)[y]/(f₀)`: if `f₀′(y)·s(y) = 1` in `k` for a sequence of
numbers `s`, then `u₀ = s(Y)` and `b₀` is the cofactor of the kernel lift at
`1 − f₀′(Y)·s(Y)`, whose residue in `k` is zero. This is the kernel lift with
`I = 1`.

`tower_root_separable` and `tower_inclusion_separable` are the root lift and
the embedding of `E = (ℤ/q)[w]/(f₀)` for `q = p^k` and a scalar unit, with
separability of `f₀` modulo `p` as the only hypothesis that is not a fact
about numbers.

`coeff_map_packed_deriv`: a coefficient homomorphism commutes with the
evaluation of the formal derivative. -/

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

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism commutes with the evaluation of the formal derivative. -/
theorem coeff_map_packed_deriv (f : PTm 2) (Q D R S p I r s x X M A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (packedDeriv Q D R S X M A) x ≐ packedDeriv p I r s (inst2 f X x) M A := by
  unfold packedDeriv
  refine coeff_map_sum f packedDerivTerm packedDerivTerm Q D R S p I r s x M _ _ hom ?_
  ipra_enter [_hi] with [hQ,hp,hom] using [subst_crossData,subst_inst2,subst_coeffHom]
  ipra_scope i sh Δ shifting [Q,D,R,S,p,I,r,s,x,X,A]
  have nat := hom_nat_scale_of_coeff_hom f Q' D' R' S' p' I' r' s' x' hQ hp hom
  refine (congrInst2 f (packed_deriv_term Q' D' R' S' X' A' i) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (packed_deriv_term p' I' r' s' (inst2 f X' x') A' i).eqSymm
  exact (coeff_map_scale f Q' D' p' I' x' _ _ _ (hom_nat_scale_at f Q' D' p' I' x' _ nat)).eqTrans
    (scalar_right_congr p' I' _ (coeff_map_power f Q' D' R' S' p' I' r' s' x' X' (pred i) hom))

omit [ModularCoefficients] in
/-- A sum is a reduced vector, with no hypothesis on the summands. -/
theorem coeff_add_reduced_any (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffAdd q F A B) ≐ coeffAdd q F A B := by
  refine (scalar_sum_vec q F one A B hq).eqTrans ?_
  refine (coeff_add_one_scaled q F A _ hq).eqTrans ?_
  exact (add_comm_vec q F A _).eqTrans ((coeff_add_one_scaled q F B A hq).eqTrans (add_comm_vec q F B A))

variable [MonicCoefficients] [PackedMonicCoefficients]

/-- From an inverse of `f₀′` in the residue field to the hypothesis of the Newton lift. -/
theorem tower_separable (p q F N A D E a S T U0 V S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0))))
    (inv :
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (sepk :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      Γ ⊢[PRAAx] coeffMul p a r T (packedDeriv p a r T (basis p a one) (succ a) A)
          (packedEval p a r T (basis p a one) a s) ≐ coeffUnit p a r T) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let Y := basis q F one
    let u0 := packedEval q F R S Y a s
    let c := coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0)
    Γ ⊢[PRAAx] c ≐ coeffMul q F R S (packedEval q F R S Y (succ a) A)
      (towerCofactor p q F R S S₂ N A a one E a V c) := by
  intro R Y u0 c
  have posq := le_trans Common.one_le_two hq
  have posp := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have ha1 := le_trans Common.one_le_two ha
  let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
  let y := basis p a one
  let x := pairT (pairT p F) (packedEvalData p a r T y F)
  let dY := packedDeriv q F R S Y (succ a) A
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hr : Γ ⊢[PRAAx] lt r (pw p a) := generator_relation_lt p a _ posp
  have hGI : Γ ⊢[PRAAx] one * a ≐ a := one_mul a
  have hAp := scalar_image_vanish p q a N A a posp posq hd high
  have topp := scalar_image_top p q a r T N A a hp posq hd ha1 hr haN lead
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p a r T x :=
    tower_residue_hom p q F a N A D one E a S zero T U0 hp hq hd hpred hF hFD size ha hGI hIE hAp topp
  have gen : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) Y x ≐ y :=
    tower_residue_generator p q F a r T hp hq hF ha hr
  have rd : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) dY x ≐
      packedDeriv p a r T y (succ a) A :=
    (coeff_map_packed_deriv _ q F R S p a r T x Y (succ a) A posq posp hom).eqTrans
      (packed_deriv_congr p a r T gen (.eqRefl _) (.eqRefl _))
  have ru : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) u0 x ≐ packedEval p a r T y a s :=
    (coeff_map_packed_eval _ q F R S p a r T x Y a s posq posp hom).eqTrans
      (packed_eval_point_congr p a r T a s gen)
  have same : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) (coeffUnit q F R S) x ≐
      inst2 (composeBody projectBody packedEvalBody) (coeffMul q F R S dY u0) x :=
    hom.andE₂.andE₁.eqTrans (sepk.eqSymm.eqTrans ((mul_pair_congr p a r T rd ru).eqSymm.eqTrans
      (coeff_map_mul _ q F R S p a r T x dY u0 hom).eqSymm))
  have hz : Γ ⊢[PRAAx] inst2 (composeBody projectBody packedEvalBody) c x ≐ coeffZero p a :=
    coeff_map_difference _ p q F R S a r T x _ _ hp hq hpred hF1 hR ha1 hr hom same
  have lift := tower_kernel_lift_monic p q F a N A D one E a S T U0 V S₂ c
    hp hq hd hpred hF hFD size ha hGI hIE haN lead high inv hz
  have redc : Γ ⊢[PRAAx] coeffScale q F one c ≐ c := coeff_add_reduced_any q F _ _ posq
  have pow1 : Γ ⊢[PRAAx] coeffPower q F R S (packedEval q F R S Y (succ a) A) one ≐
      packedEval q F R S Y (succ a) A :=
    (coeff_power_succ q F R S _ zero).eqTrans
      ((mul_pair_congr q F R S (coeff_power_zero q F R S _) (.eqRefl _)).eqTrans
        ((monic_unit_action q F R S _ hq hF1 hR).eqTrans (monic_eval_reduced q F R S Y (succ a) A posq)))
  exact redc.eqSymm.eqTrans (lift.eqTrans (mul_pair_congr q F R S pow1 (.eqRefl _)))

/-- The exact root of `f₀` in the tower packet with a scalar unit, from separability of
`f₀` in the residue field. -/
theorem tower_root_separable (p k F N A D E a S T u v S₂ s : PTm n)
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
    let Y := basis q F one
    let X := packedEval q F R S Y (succ a) A
    let u0 := packedEval q F R S Y a s
    let b0 := towerCofactor p q F R S S₂ N A a one E a (coeffScale q F v (basis q F zero))
      (coeffSub q F (coeffUnit q F R S) (coeffMul q F R S (packedDeriv q F R S Y (succ a) A) u0))
    let W := newtonRoot q F R S (succ a) A Y u0 (D * k)
    let U := newtonInv q F R S (succ a) A Y u0 (D * k)
    let C := newtonWitC q F R S (succ a) A X Y u0 (coeffUnit q F R S) b0 (D * k)
    Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0 ⋏
      coeffScale q F one W ≐ W ⋏
      packedEval q F R S W (succ a) A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W (succ a) A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F Y (coeffMul q F R S X C) := by
  intro q U0 R Y X u0 b0 W U C
  have posp := le_trans Common.one_le_two hp
  have hpp := Common.pos_of_one_le posp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw hpp hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp)
      (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have self : Γ ⊢[PRAAx] dvd q q :=
    LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le posq)
  have inv := scalar_unit_inverse q F R S u v hq hF1 hR huv
  have sep := tower_separable p q F N A D E a S T U0 (coeffScale q F v (basis q F zero)) S₂ s
    hp hq hd (pred_rem_of_dvd p q posp posq hd) hF hFD size ha hIE haN lead high inv sepk
  exact tower_root p k F N A D a S U0 u0 b0 hq hF hFD size haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
    (monic_eval_reduced q F R S Y a s posq) sep

/-- The embedding of `E = (ℤ/q)[w]/(f₀)` into the tower packet with a scalar unit, from
separability of `f₀` in the residue field. -/
theorem tower_inclusion_separable (p k F N A D E a S S0 T u v S₂ s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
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
    let R0 := generatorRelation q a (residueVector q a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a) := by
  intro q U0 R u0 W R0
  have posp := le_trans Common.one_le_two hp
  have hpp := Common.pos_of_one_le posp
  have hd : Γ ⊢[PRAAx] dvd p q := dvd_congr_left (pw_one p) (pw_dvd_pw hpp hk)
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have self : Γ ⊢[PRAAx] dvd q q :=
    LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le posq)
  have lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have inv := scalar_unit_inverse q F R S u v hq hF1 hR huv
  have sep := tower_separable p q F N A D E a S T U0 (coeffScale q F v (basis q F zero)) S₂ s
    hp hq hd (pred_rem_of_dvd p q posp posq hd) hF hFD size ha hIE haN lead high inv sepk
  exact tower_inclusion p k F N A D a S S0 U0 u0
    (towerCofactor p q F R S S₂ N A a one E a (coeffScale q F v (basis q F zero))
      (coeffSub q F (coeffUnit q F R S)
        (coeffMul q F R S (packedDeriv q F R S (basis q F one) (succ a) A) u0)))
    hq hF hFD size ha haN
    (scalar_image_vanish q q F N A a posq posq self high)
    (scalar_image_top q q F R S N A a hq posq self hF1 hR haN lead)
    hA1 (monic_eval_reduced q F R S (basis q F one) a s posq) sep

#print axioms coeff_map_packed_deriv
#print axioms coeff_add_reduced_any
#print axioms tower_separable
#print axioms tower_root_separable
#print axioms tower_inclusion_separable

end LeanProofs.IPRA.Algebra.FiniteSeries
