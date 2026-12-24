import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitExpansion
import IPRADerivations.Core.Powers

/-! # Geometric growth of powers from expansion and small mixed products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalMatrixAlgebra (matEq_symm matEq_trans)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v T : PTm 1}

/-- Carry the expansion for the next step alongside the accumulated bound. -/
theorem UnitExpansion.power_lower (h : UnitExpansion M x p v T)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v)
    (pos : le one T ∈ theory M x)
    (first : le (T * unitSize p.d p.D p.e) (unitSize p.d p.D v) ∈ theory M x) (k : PTm 1) :
    le (pw T k * unitSize p.d p.D p.e)
      (unitSize p.d p.D (powerValue p.E p.e p.d v k)) ∈ theory M x := by
  let H (i : PTm 1) := unitSize p.d p.D (powerValue p.E p.e p.d v i)
  let F (i : PTm 2) := unitSize (Syn.shift p.d) (Syn.shift p.D)
    (powerValue (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d) (Syn.shift v) i)
  let φ := le (pw (Syn.shift T) (var 0) * Syn.shift (unitSize p.d p.D p.e)) (F (var 0)) ⋏
    le (Syn.shift T * F (var 0)) (F (succ (var 0)))
  refine (bounded_induction (M := M) (x := x)
    (P := fun i => le (pw T i * unitSize p.d p.D p.e) (H i) ∈ theory M x ∧
      le (T * H i) (H (succ i)) ∈ theory M x)
    k (BoundedTest.qf (φ := φ) ⟨trivial,trivial⟩) ?_ ?_ ?_).1
  · intro i
    simp only [φ,F,H,Fm.subst_and,subst_le,subst_unitSize,subst_powerValue,PTm.subst_mul,
      PTm.subst_succ,pw,subst_ap2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,mem_and_iff]
  · have eq := (a.power ord (succ zero)).size_congr a (by
      ipra_derive [ord]
      refine matEq_trans (powerValue_succ p.E p.e p.d v zero) ?_
      have z := powerValue_zero (Γ := [orderData p.E p.e p.d p.D]) p.E p.e p.d v
      ipra_alg_expr ord.andE₁.andE₁ with [z]
      rw [z,_root_.mul_one])
    constructor
    · ipra_derive [z := a.size_power_zero ord]
      exact le_congr ((congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
        z.eqSymm (le_refl _)
    ipra_derive [z := a.size_power_zero ord,eq,first]
    exact le_congr (congrMul (.eqRefl _) z.eqSymm) eq.eqSymm first
  · rintro i _ ⟨lo,adv⟩
    constructor
    · ipra_derive [lo,adv]
      refine le_congr ?_ (.eqRefl _) (le_trans (mul_le_mul_left T lo) adv)
      exact (mul_assoc _ _ _).eqSymm.eqTrans
        (congrMul ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm) (.eqRefl _))
    have step := h.step ord a (a.power ord i) (a.power ord (succ i)) (by
      ipra_derive []
      exact matEq_symm (powerValue_succ _ _ _ _ _)) (by
      ipra_derive [pos,adv]
      exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (H i) pos)) adv)
    ipra_derive [step,eq := a.size_power_succ ord (succ i)]
    exact le_congr (.eqRefl _) eq.eqSymm step

#print axioms UnitExpansion.power_lower

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
