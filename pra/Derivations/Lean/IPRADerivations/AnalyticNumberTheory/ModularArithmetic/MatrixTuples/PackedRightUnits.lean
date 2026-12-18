import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra

/-! # Changing the source basis of a rectangular equation

A right inverse to the change of basis suffices both to cancel the
change in the equation and to undo its transposed action on candidates. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d t X A B C E F U D V W : PTm n}

theorem mul_restore (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] mul p d d d U D ≐ unit p d)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) :
    Γ ⊢[PRAAx] mul p m d d (mul p m d d A U) D ≐ A :=
  (mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) h).eqTrans (mul_unit hp ha))

theorem transpose_restore (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] mul p d d d U D ≐ unit p d)
    (ha : Γ ⊢[PRAAx] lt A (size p d m)) :
    Γ ⊢[PRAAx] mul p d d m (transpose p d d D) (mul p d d m (transpose p d d U) A) ≐ A := by
  have h₁ := le_trans Common.one_le_two hp
  have e := (transpose_mul d d d U D h₁).eqSymm.eqTrans
    ((transpose_eq p d d h).eqTrans (transpose_unit d hp))
  exact (mul_assoc _ _ _ _ _ _ _ h₁).eqSymm.eqTrans
    ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (unit_mul hp ha))

theorem eqb_mul_right (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] mul p d d d U D ≐ unit p d)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) (hb : Γ ⊢[PRAAx] lt B (size p m d)) :
    Γ ⊢[PRAAx] eqb (mul p m d d A U) (mul p m d d B U) ≐ eqb A B := by
  refine Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE (mul_eq _ _ _ _ .hyp0 (.eqRefl _)))))
    (.impI ?_)
  exact (mul_restore hp.wk h.wk ha.wk).eqSymm.eqTrans
    ((mul_eq _ _ _ _ .hyp0 (.eqRefl _)).eqTrans (mul_restore hp.wk h.wk hb.wk))

theorem left_mul (m t d X A V U : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] left p m t d X (mul p m d d A U) (mul p t d d V U) ≐
      mul p m d d (left p m t d X A V) U :=
  (add_eq p m d (.eqRefl _) (mul_assoc m t d d X V U hp).eqSymm).eqTrans
    (add_mul m d d A (mul p m t d X V) U hp).eqSymm

theorem scale_equation (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] mul p d d d U D ≐ unit p d) (hc : Γ ⊢[PRAAx] lt C (size p m d))
    (ha : Γ ⊢[PRAAx] E ≐ mul p m d d A U) (hv : Γ ⊢[PRAAx] W ≐ mul p t d d V U)
    (he : Γ ⊢[PRAAx] F ≐ mul p m d d C U) :
    Γ ⊢[PRAAx] eqb (left p m t d X E W) F ≐ eqb (left p m t d X A V) C := by
  have h₁ := le_trans Common.one_le_two hp
  have e := (add_eq p m d ha (mul_eq p m t d (.eqRefl X) hv)).eqTrans (left_mul m t d X A V U h₁)
  exact (Common.congrEqb e he).eqTrans (eqb_mul_right hp h (add_lt _ _ _ _ h₁) hc)

#print axioms transpose_restore
#print axioms scale_equation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
