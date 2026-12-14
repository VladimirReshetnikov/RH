import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Divisibility of the coefficients of a finite series

Each entry may have its own quotient witness. The action of a coefficient
on such a series depends only on the corresponding scalar multiple. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coeffDivisible (q F p A : PTm n) :=
  Fm.ex (Syn.shift A ≐ coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift p) (var 0))
omit [Coefficients] in
ipra_subst coeffDivisible [Syn.subst_shift,Syn.shift_subst,subst_coeffScale]

def jetDivisible (q F p N Z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    coeffDivisible (Syn.shift q) (Syn.shift F) (Syn.shift p) (entry (Syn.shift Z) (var 0)))
omit [Coefficients] in
ipra_subst jetDivisible [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_coeffDivisible]

theorem coeff_divisible_of_scale (q F p A V : PTm n) (row : Γ ⊢[PRAAx] A ≐ coeffScale q F p V) :
    Γ ⊢[PRAAx] coeffDivisible q F p A := by
  unfold coeffDivisible
  refine .exI V ?_
  ipra_ind_simp [subst_coeffScale,Syn.subst_inst_shift]
  exact row

theorem jet_divisible_at (q F p N Z i : PTm n) (div : Γ ⊢[PRAAx] jetDivisible q F p N Z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffDivisible q F p (entry Z i) := by
  ipra_elim div at i with [hi] using [jetDivisible,subst_entry,subst_coeffDivisible]

theorem coeff_mul_congr_of_scale (q F R S p A X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (div : Γ ⊢[PRAAx] coeffDivisible q F p A)
    (eq : Γ ⊢[PRAAx] coeffScale q F p X ≐ coeffScale q F p Y) :
    Γ ⊢[PRAAx] coeffMul q F R S X A ≐ coeffMul q F R S Y A := by
  unfold coeffDivisible at div
  ipra_obtain row := div with [hq,hF,eq] using [subst_coeffMul,subst_coeffScale]
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) row).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ eq (.eqRefl _)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) row.eqSymm)

theorem jet_act_congr_of_scale (q F R S p N Z X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (div : Γ ⊢[PRAAx] jetDivisible q F p N Z)
    (eq : Γ ⊢[PRAAx] coeffScale q F p X ≐ coeffScale q F p Y) :
    Γ ⊢[PRAAx] jetAct q F R S N X Z ≐ jetAct q F R S N Y Z := by
  unfold jetDivisible at div
  apply sequence_congr_bounded jetActBody jetActBody
  ipra_enter [hi] with [hq,hF,eq] using [subst_jetActData,subst_coeffScale]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  exact coeff_mul_congr_of_scale _ _ _ _ _ _ _ _ hq hF (div.allOpen.wk.impE hi) eq

#print axioms subst_coeffDivisible
#print axioms subst_jetDivisible
#print axioms coeff_divisible_of_scale
#print axioms jet_divisible_at
#print axioms coeff_mul_congr_of_scale
#print axioms jet_act_congr_of_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
