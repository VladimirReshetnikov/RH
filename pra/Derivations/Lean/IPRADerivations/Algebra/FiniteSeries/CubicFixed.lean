import IPRADerivations.Algebra.FiniteSeries.CubicIteration
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum

/-! # The iterated solution of the cubic is fixed by the unit

Each step `Y² + a·X·Y − X³` of the iteration that solves `x + x³ = y² + a x y`
is a sum of products with a factor fixed by the unit (the monomial `Y = T`
or the previous iterate), so every iterate is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The zero series is fixed by the unit. -/
theorem jet_act_unit_zero (q F R S N : PTm n) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) (jetZero q F N) ≐ jetZero q F N := by
  apply sequence_congr_bounded jetActBody (var 1)
  ipra_enter [hi] using [subst_jetActData,subst_coeffUnit,subst_coeffZero]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at _ _ _ _ hi)).eqTrans (empty_product _ _ _ _ _)

/-- A product with a factor fixed by the unit is fixed by the unit. -/
theorem jet_mul_fixed_left (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) (jetMul q F R S N A B) ≐ jetMul q F R S N A B :=
  (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (jet_mul_congr _ _ _ _ _ fix (.eqRefl _))

theorem cubic_iteration_fixed (q F R S d a i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) (cubicIteration q F R S d a i) ≐
      cubicIteration q F R S d a i := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_jetAct,subst_coeffUnit,subst_cubicIteration]
  · ipra_rw [cubic_iteration_zero] using [subst_jetAct]
    exact jet_act_unit_zero _ _ _ _ _
  · ipra_step [ih] with [hq,hF,hR,pos] using [subst_jetAct,subst_coeffUnit,subst_cubicIteration,pw]
    ipra_rw [cubic_iteration_succ] using [subst_jetAct]
    ipra_scope i sh Δ shifting [q,F,R,S,d,a]
    let N := succ d'
    let u := coeffUnit q' F' R' S'
    let Y := jetMonomial q' F' N one u
    let X := cubicIteration q' F' R' S' d' a' i
    have fixY : Δ ⊢[PRAAx] jetAct q' F' R' S' N u Y ≐ Y :=
      (jet_act_monomial _ _ _ _ _ _ _ _ pos).eqTrans
        (jet_monomial_congr _ _ _ (.eqRefl _) (unit_square _ _ _ _ hq hF hR))
    have fixX : Δ ⊢[PRAAx] jetAct q' F' R' S' N u X ≐ X := ih
    have t1 := jet_mul_fixed_left q' F' R' S' N Y Y hq hF hR fixY
    have fixXY := jet_mul_fixed_left q' F' R' S' N X Y hq hF hR fixX
    have t2 : Δ ⊢[PRAAx] jetAct q' F' R' S' N u (jetAct q' F' R' S' N a' (jetMul q' F' R' S' N X Y)) ≐
        jetAct q' F' R' S' N a' (jetMul q' F' R' S' N X Y) :=
      (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans
        ((jet_act_congr _ _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ pos hF) (.eqRefl _)).eqTrans
          ((jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
            (jet_act_congr _ _ _ _ _ (.eqRefl _) fixXY)))
    have fixXX := jet_mul_fixed_left q' F' R' S' N X X hq hF hR fixX
    have fixXXX := jet_mul_fixed_left q' F' R' S' N (jetMul q' F' R' S' N X X) X hq hF hR fixXX
    have t3 := (jet_act_scale q' F' R' S' N u (pred q') _ pos hF).eqTrans
      (jet_scale_congr _ _ _ (.eqRefl _) fixXXX)
    unfold cubicStep
    exact (jet_act_add _ _ _ _ _ _ _ _ pos).eqTrans (jet_add_congr _ _ _
      ((jet_act_add _ _ _ _ _ _ _ _ pos).eqTrans (jet_add_congr _ _ _ t1 t2)) t3)

#print axioms jet_act_unit_zero
#print axioms cubic_iteration_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
