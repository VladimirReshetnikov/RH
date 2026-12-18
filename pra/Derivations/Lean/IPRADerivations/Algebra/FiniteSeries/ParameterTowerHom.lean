import IPRADerivations.Algebra.FiniteSeries.TowerRoot
import IPRADerivations.Algebra.FiniteSeries.MonicVariables
import IPRADerivations.Algebra.FiniteSeries.MonicParameter
import IPRADerivations.Algebra.FiniteSeries.CoordinateEvaluation
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.TowerResidueHomLead

/-! # The parameter ring maps into the tower

Let `(ℤ/q)[X]/(R₁)` be a packet of degree `D` whose generator satisfies
`X^D = p·u` for a scalar `u`, as the parameter packet of degree one does. The
tower packet `(ℤ/q)[Y]/(A(Y)^D − p·u)` contains the element `A(Y)`, whose
`D`-th power is `p·u` (`tower_parameter_power`). So evaluation at `A(Y)` is a
coefficient homomorphism from the first packet into the tower packet
(`parameter_tower_hom`), and it sends the generator to `A(Y)`
(`parameter_tower_generator`).

Statements over the parameter packet that are natural under coefficient
homomorphisms therefore hold over the tower packet at the tower parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation
  generator_relation_lt)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable [Coefficients] [ModularCoefficients] [UnitalCoefficients] [MonicCoefficients]
  [CoordinateCoefficients]

omit [MonicCoefficients] [CoordinateCoefficients] in
/-- Evaluation at an element that is its own reduction sends the generator to that element. -/
theorem parameter_tower_generator (q F R S X D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le two D) (hX : Γ ⊢[PRAAx] coeffScale q F one X ≐ X) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (basis q D one) (packedEvalData q F R S X D) ≐ X :=
  (monic_eval_at _ _ _ _ _ _ _).eqTrans
    ((monic_eval_basis q F R S X D one hq hF hR hD).eqTrans
      (coeff_power_one_of_red q F R S X hq hF hR hX))

omit [UnitalCoefficients] in
/-- Evaluation at the tower parameter is a coefficient homomorphism from a packet whose generator
has `D`-th power `p·u`, for a scalar `u`, into the tower packet built with the same scalar. -/
theorem parameter_tower_hom (p k D R₁ S₁ F N A a S u : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le two D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw (pw p k) D))
    (rel : Γ ⊢[PRAAx] generatorPower (pw p k) D R₁ S₁ D ≐
      coeffScale (pw p k) D p (coeffScale (pw p k) D u (coeffUnit (pw p k) D R₁ S₁)))
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove (pw p k) F N (scalarImage (pw p k) F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage (pw p k) F N A) a ≐ basis (pw p k) F zero) :
    let q := pw p k
    let U0 := coeffScale q F u (coeffUnit q F zero zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] coeffHom packedEvalBody q D R₁ S₁ q F R S (packedEvalData q F R S X D) := by
  intro q U0 R X
  have pos := le_trans Common.one_le_two hq
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have hF1 := le_trans Common.one_le_two hF
  have hD1 := le_trans Common.one_le_two hD
  refine monic_eval_hom q D R₁ S₁ F R S X hq hD hR₁ hF1 hR ?_
  unfold generatorPower at rel
  refine (monic_eval_congr _ _ _ _ _ _ rel).eqTrans ?_
  refine (monic_eval_scale q F R S X D p _ pos).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((monic_eval_scale q F R S X D u _ pos).eqTrans
    (scalar_right_congr _ _ _ ((monic_eval_unit q D R₁ S₁ F R S X hq hD1 hR₁ hF1 hR).eqTrans
      (monic_same_unit q F R S hq hF1 hR).eqSymm)))).eqTrans ?_
  exact (tower_parameter_power p k F N A D a S U0 hq hF hFD size haN hA top).eqSymm

/-- The same for a sequence that is monic of degree `a` modulo `p^k`, with the facts a user of the
homomorphism needs: the size of the modulus, the bound of the tower relation, and the image of the
generator. -/
theorem parameter_tower_hom_of_lead (p k D R₁ S₁ F N A a S u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le two D) (hR₁ : Γ ⊢[PRAAx] lt R₁ (pw (pw p k) D))
    (rel : Γ ⊢[PRAAx] generatorPower (pw p k) D R₁ S₁ D ≐
      coeffScale (pw p k) D p (coeffScale (pw p k) D u (coeffUnit (pw p k) D R₁ S₁)))
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0)))) :
    let q := pw p k
    let U0 := coeffScale q F u (coeffUnit q F zero zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    Γ ⊢[PRAAx] le two q ⋏ lt R (pw q F) ⋏
      inst2 packedEvalBody (basis q D one) (packedEvalData q F R S X D) ≐ X ⋏
      coeffHom packedEvalBody q D R₁ S₁ q F R S (packedEvalData q F R S X D) := by
  intro q U0 R X
  have pos := le_trans Common.one_le_two hp
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have posq := le_trans Common.one_le_two hq
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hF1 := le_trans Common.one_le_two hF
  have dq : Γ ⊢[PRAAx] dvd q q := pw_dvd_pw (Common.pos_of_one_le pos) (le_refl k)
  have hA := scalar_image_vanish q q F N A a posq posq dq high
  have top := scalar_image_top q q F R S N A a hq posq dq hF1 hR haN lead
  have red := monic_eval_reduced q F R S (basis q F one) (succ a) A posq
  exact .andI hq (.andI hR (.andI (parameter_tower_generator q F R S X D hq hF1 hR hD red)
    (parameter_tower_hom p k D R₁ S₁ F N A a S u hq hD hR₁ rel hF hFD size haN hA top)))

#print axioms parameter_tower_generator
#print axioms parameter_tower_hom
#print axioms parameter_tower_hom_of_lead

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
