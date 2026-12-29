import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLineFlag
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorner

/-! # Polynomial identities on a split invariant frame

The inclusion of a frame intertwines all polynomial evaluations
of the ambient and restricted actions. A left inverse transports
an annihilating power to the action in frame coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t V L A B R S z d j : PTm n} {H : PTm 2}

theorem hornerStep_intertwine (a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m t))
    (act : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V B)
    (h : Γ ⊢[PRAAx] mul p m m t R V ≐ mul p m t t V S) :
    Γ ⊢[PRAAx] mul p m m t (hornerStep p m A R a) V ≐ mul p m t t V (hornerStep p t B S a) := by
  have u := le_trans Common.one_le_two hp
  unfold hornerStep
  exact ipra_chain [add_mul _ _ _ _ _ _ u,
    add_eq _ _ _ (intertwine_product u act h) (scalarMatrix_slide a hp hv), ← mul_add _ _ _ _ _ _ u]

theorem horner_intertwine (H : PTm 2) (z d : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p m t))
    (act : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V B) :
    Γ ⊢[PRAAx] mul p m m t (horner H p m A z d) V ≐ mul p m t t V (horner H p t B z d) := by
  ipra_induct d using [subst_mul,subst_horner]
  · have u := le_trans Common.one_le_two hp
    ipra_rw* [horner_zero] using [subst_mul]
    exact (zero_mul_matrix _ _ _ _ u).eqTrans (mul_zero _ _ _ _ u).eqSymm
  ipra_step [ih] with [hp,hv,act] using [subst_size,subst_mul,subst_horner]
  ipra_rw* [horner_succ] using [subst_mul]
  exact hornerStep_intertwine _ hp hv act ih

theorem restrict_power_annihilator
    (hp : Γ ⊢[PRAAx] le two p) (hv : Γ ⊢[PRAAx] lt V (size p m t))
    (inv : Γ ⊢[PRAAx] mul p t m t L V ≐ unit p t)
    (act : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V B)
    (kill : Γ ⊢[PRAAx] matrixPower p m (horner H p m A z d) j ≐ zero) :
    Γ ⊢[PRAAx] matrixPower p t (horner H p t B z d) j ≐ zero := by
  have u := le_trans Common.one_le_two hp
  have e := matrixPower_intertwine j hp hv (horner_intertwine H z d hp hv act)
  have q := ipra_chain [← e, mul_eq _ _ _ _ kill (.eqRefl _),zero_mul_matrix _ _ _ _ u]
  exact ipra_chain [← frame_recovers hp inv (matrixPower_lt t (horner H p t B z d) j u),
    mul_eq _ _ _ _ (.eqRefl _) q, mul_zero _ _ _ _ u]

#print axioms hornerStep_intertwine
#print axioms horner_intertwine
#print axioms restrict_power_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
