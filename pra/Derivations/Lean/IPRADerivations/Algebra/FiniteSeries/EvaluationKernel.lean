import IPRADerivations.Algebra.FiniteSeries.CoordinateScalarMap
import IPRADerivations.Algebra.FiniteSeries.CoefficientMap
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # A homomorphism that kills the point of evaluation keeps the constant term

A coefficient homomorphism commutes with the evaluation of a vector of
integer coefficients at a point (`coeff_map_packed_eval`): the evaluation is
a sum of terms `a_i·X^i`, and the homomorphism respects sums, natural
scaling and powers.

The evaluation of two coefficients at the zero point is the scalar of the
first one (`packed_eval_two_origin`). So if a homomorphism sends `X` to
zero, it sends the evaluation `a₀ + a₁·X` to the scalar `a₀·1`
(`null_point_constant`). Applied to the evaluation homomorphism of the
quadratic packet at a square root `α` of `−δ`, followed by a projection in
which `α` vanishes: every element goes to the scalar of its constant
coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A coefficient homomorphism commutes with the evaluation of integer coefficients at a point. -/
theorem coeff_map_packed_eval (f : PTm 2) (Q D R S p I r s x X F A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (packedEval Q D R S X F A) x ≐ packedEval p I r s (inst2 f X x) F A := by
  unfold packedEval
  refine coeff_map_sum f packedEvalTerm packedEvalTerm Q D R S p I r s x F _ _ hom ?_
  ipra_enter [_hi] with [hQ,hp,hom] using [subst_crossData,subst_inst2,subst_coeffHom]
  ipra_scope i sh Δ shifting [Q,D,R,S,p,I,r,s,x,X,A]
  have nat := hom_nat_scale_of_coeff_hom f Q' D' R' S' p' I' r' s' x' hQ hp hom
  refine (congrInst2 f (monic_eval_term Q' D' R' S' X' A' i) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (monic_eval_term p' I' r' s' (inst2 f X' x') A' i).eqSymm
  exact (coeff_map_scale f Q' D' p' I' x' _ _ _ (hom_nat_scale_at f Q' D' p' I' x' _ nat)).eqTrans
    (scalar_right_congr p' I' _ (coeff_map_power f Q' D' R' S' p' I' r' s' x' X' i hom))

omit [ModularCoefficients] [CoordinateCoefficients] in
/-- The evaluation depends only on the value of the point. -/
theorem packed_eval_point_congr (q J r s F A : PTm n) {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] packedEval q J r s X F A ≐ packedEval q J r s Y F A := by
  ipra_rw [h] using [subst_packedEval]

omit [ModularCoefficients] [CoordinateCoefficients] in
/-- The evaluation of two coefficients at the zero point is the scalar of the first. -/
theorem packed_eval_two_origin (q J r s A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s (coeffZero q J) two A ≐ coeffScalar q J r s (entry A zero) := by
  let Z := coeffZero q J
  let y := crossData q J r s Z A zero
  have t0 : Γ ⊢[PRAAx] inst2 packedEvalTerm zero y ≐ coeffScalar q J r s (entry A zero) :=
    (monic_eval_term q J r s Z A zero).eqTrans
      (scalar_right_congr q J _ (coeff_power_zero q J r s Z))
  have p1 : Γ ⊢[PRAAx] coeffPower q J r s Z one ≐ coeffZero q J :=
    (coeff_power_succ q J r s Z zero).eqTrans (empty_product q J r s _)
  have t1 : Γ ⊢[PRAAx] inst2 packedEvalTerm one y ≐ coeffZero q J :=
    (monic_eval_term q J r s Z A one).eqTrans
      ((scalar_right_congr q J _ p1).eqTrans (scalar_zero_vec q J _))
  unfold packedEval
  refine (coeff_sum_succ packedEvalTerm q J one y).eqTrans ?_
  refine (sum_congr q J ((coeff_sum_succ packedEvalTerm q J zero y).eqTrans
    (sum_congr q J (coeff_sum_zero packedEvalTerm q J y) t0)) t1).eqTrans ?_
  refine (sum_congr q J (zero_scalar q J (entry A zero) (coeffUnit q J r s) hq) (.eqRefl _)).eqTrans ?_
  exact (add_comm_vec q J _ _).eqTrans (zero_scalar q J (entry A zero) (coeffUnit q J r s) hq)

/-- A homomorphism that sends the point to zero sends the evaluation of two coefficients to the
scalar of the first. -/
theorem null_point_constant (f : PTm 2) (Q D R S p I r s x X A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (null : Γ ⊢[PRAAx] inst2 f X x ≐ coeffZero p I) :
    Γ ⊢[PRAAx] inst2 f (packedEval Q D R S X two A) x ≐ coeffScalar p I r s (entry A zero) :=
  (coeff_map_packed_eval f Q D R S p I r s x X two A hQ hp hom).eqTrans
    ((packed_eval_point_congr p I r s two A null).eqTrans (packed_eval_two_origin p I r s A hp))

/-- The same for the image of an element under the evaluation homomorphism at the point. -/
theorem null_point_image (f : PTm 2) (Q D R S p I r s x X A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (null : Γ ⊢[PRAAx] inst2 f X x ≐ coeffZero p I) :
    Γ ⊢[PRAAx] inst2 f (inst2 packedEvalBody A (packedEvalData Q D R S X two)) x ≐
      coeffScalar p I r s (entry A zero) :=
  (congrInst2 f (monic_eval_at Q D R S X two A) (.eqRefl x)).eqTrans
    (null_point_constant f Q D R S p I r s x X A hQ hp hom null)

#print axioms coeff_map_packed_eval
#print axioms packed_eval_point_congr
#print axioms packed_eval_two_origin
#print axioms null_point_constant
#print axioms null_point_image

end LeanProofs.IPRA.Algebra.FiniteSeries
