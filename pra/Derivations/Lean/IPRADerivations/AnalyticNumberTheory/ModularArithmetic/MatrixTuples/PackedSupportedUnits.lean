import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameSearch

/-! # Support on an invertible matrix forces invertibility

Use the zero target to exclude nonzero left annihilators, then solve
the Sylvester equation with identity right hand side. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t d T C R : PTm n}

theorem trivial_target_zero (m : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] mul p d d d C R ≐ unit p d) :
    Γ ⊢[PRAAx] homCount p m d zero C ≐ one := by
  have h := le_trans Common.one_le_two hp
  refine trivial_of_zero h ?_
  ipra_enter [hv,e] with [hp,h,hr] using [subst_size,subst_unit,subst_mul]
  exact (mul_restore hp hr hv).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (e.eqSymm.eqTrans (zero_mul_matrix _ _ _ _ h)) (.eqRefl _)).eqTrans
      (zero_mul_matrix _ _ _ _ h))

theorem frame_of_trivial_target (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCount p t t zero T ≐ one) :
    Γ ⊢[PRAAx] frameTest p t t T ≐ one := by
  have a := unit_lt t hp
  refine frameTest_of (solveSylvester_spec hp h a).andE₁ ((solveSylvester_equation hp h a).eqSymm.eqTrans ?_)
  exact (add_eq _ _ _ (zero_mul_matrix _ _ _ _ hp) (.eqRefl _)).eqTrans
    ((add_comm _ _ _ _ hp).eqTrans (add_zero hp a))

theorem homSupport_unit (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le t N)
    (hr : Γ ⊢[PRAAx] mul p d d d C R ≐ unit p d) (h : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one) :
    Γ ⊢[PRAAx] frameTest p t t T ≐ one := by
  have a := le_trans Common.one_le_two hp
  exact frame_of_trivial_target a (homSupport_at h hn (zero_lt _ _ a) (trivial_target_zero _ hp hr))

#print axioms homSupport_unit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
