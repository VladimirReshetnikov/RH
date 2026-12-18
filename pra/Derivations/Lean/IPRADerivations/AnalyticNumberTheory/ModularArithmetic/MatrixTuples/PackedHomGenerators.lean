import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerPeel

/-! # A list of intertwiners generates only intertwiners

The scalar matrices act on the right. Commutation with the source
matrix B, including at the zero scalar, makes this action preserve
the intertwining equation. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d t k j w z T B A C M : PTm n}
variable {U S : PTm 2}

def homGenerators (U : PTm 2) (p d t k T B w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    mul (Syn.shift p) (Syn.shift t) (Syn.shift t) (Syn.shift d)
      (Syn.shift T) (inst2 U (var 0) (Syn.shift w)) ≐
    mul (Syn.shift p) (Syn.shift t) (Syn.shift d) (Syn.shift d)
      (inst2 U (var 0) (Syn.shift w)) (Syn.shift B))

ipra_subst homGenerators [Syn.shift_subst,Syn.subst_shift,subst_mul,subst_inst2]

theorem homGenerators_at (h : Γ ⊢[PRAAx] homGenerators U p d t k T B w) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] mul p t t d T (inst2 U j w) ≐ mul p t d d (inst2 U j w) B := by
  unfold homGenerators at h
  ipra_elim h at j with [hj] using [subst_mul,subst_inst2]

theorem intertwines_add (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B)
    (hc : Γ ⊢[PRAAx] mul p t t d T C ≐ mul p t d d C B) :
    Γ ⊢[PRAAx] mul p t t d T (add p t d A C) ≐ mul p t d d (add p t d A C) B :=
  (mul_add _ _ _ _ _ _ hp).eqTrans ((add_eq _ _ _ ha hc).eqTrans (add_mul _ _ _ _ _ _ hp).eqSymm)

theorem intertwines_mul_commuting (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B)
    (hc : Γ ⊢[PRAAx] commutes p d B M) :
    Γ ⊢[PRAAx] mul p t t d T (mul p t d d A M) ≐ mul p t d d (mul p t d d A M) B := by
  refine (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans ((mul_eq _ _ _ _ ha (.eqRefl _)).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ hp).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) hc.eqSymm).eqTrans (mul_assoc _ _ _ _ _ _ _ hp).eqSymm)

theorem lower_intertwines (i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z) (h : Γ ⊢[PRAAx] homGenerators U p d t k T B w) :
    Γ ⊢[PRAAx] mul p t t d T (lower U S p zero d t k i w z) ≐
      mul p t d d (lower U S p zero d t k i w z) B := by
  ipra_induct_upto k using [subst_lower,subst_mul]
  · ipra_rw [lower_zero] using [subst_mul]
    exact (mul_zero _ _ _ _ hp).eqTrans (zero_mul_matrix _ _ _ _ hp).eqSymm
  ipra_step [ih,hj] with [hp,hc,h] using [subst_lower,subst_mul,subst_rowChart,subst_homGenerators]
  ipra_rw [lower_step] using [subst_mul]
  exact intertwines_add hp ih (intertwines_mul_commuting hp (homGenerators_at h hj)
    (rowChart_at hc (column_lt _ _ _ hp)).andE₂.andE₁)

#print axioms lower_intertwines

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
