import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCorrection

/-! # Translating an affine block equation by a solution

Adding the same right summand to both sides leaves the equality bit
unchanged. Applying this to A + X V = C allows a solution of the
affine equation to be subtracted from every candidate. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d t A B C D E F U V W : PTm n}

theorem add_cancel (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) (hb : Γ ⊢[PRAAx] lt B (size p m d))
    (h : Γ ⊢[PRAAx] add p m d A C ≐ add p m d B C) : Γ ⊢[PRAAx] A ≐ B := by
  have e := (add_comm m d C A hp).eqTrans (h.eqTrans (add_comm m d B C hp))
  have k := add_eq p m d e (.eqRefl (Algebra.WordTranslations.minus p (d*m) C))
  exact (sub_add_left C hp ha).eqSymm.eqTrans (k.eqTrans (sub_add_left C hp hb))

theorem eqb_add (C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) (hb : Γ ⊢[PRAAx] lt B (size p m d)) :
    Γ ⊢[PRAAx] eqb (add p m d A C) (add p m d B C) ≐ eqb A B :=
  Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE (add_eq p m d .hyp0 (.eqRefl _)))))
    (.impI (add_cancel hp.wk ha.wk hb.wk .hyp0))

theorem add_exchange (m d A B C D : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p m d (add p m d A B) (add p m d C D) ≐
      add p m d (add p m d A C) (add p m d B D) := by
  refine (add_assoc _ _ _ _ _ hp).eqTrans (Prf.eqTrans ?_ (add_assoc _ _ _ _ _ hp).eqSymm)
  exact add_eq p m d (.eqRefl _)
    ((add_assoc _ _ _ _ _ hp).eqSymm.eqTrans
      ((add_eq p m d (add_comm _ _ _ _ hp) (.eqRefl _)).eqTrans (add_assoc _ _ _ _ _ hp)))

def left (p m t d X A V : PTm n) := add p m d A (mul p m t d X V)
ipra_subst left [subst_add,subst_mul]

theorem left_add (m t d X A B U V : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] left p m t d X (add p m d A B) (add p t d U V) ≐
      add p m d (left p m t d X A U) (left p m t d X B V) :=
  (add_eq p m d (.eqRefl _) (mul_add m t d X U V hp)).eqTrans
    (add_exchange m d A B (mul p m t d X U) (mul p m t d X V) hp)

theorem translate_equation (X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] lt C (size p m d))
    (ha : Γ ⊢[PRAAx] E ≐ add p m d A B) (hv : Γ ⊢[PRAAx] W ≐ add p t d U V)
    (he : Γ ⊢[PRAAx] F ≐ add p m d C D) (hit : Γ ⊢[PRAAx] left p m t d X B V ≐ D) :
    Γ ⊢[PRAAx] eqb (left p m t d X E W) F ≐ eqb (left p m t d X A U) C := by
  have a := (add_eq p m d ha (mul_eq p m t d (.eqRefl X) hv)).eqTrans
    ((left_add m t d X A B U V hp).eqTrans (add_eq p m d (.eqRefl _) hit))
  exact (Common.congrEqb a he).eqTrans (eqb_add D hp (add_lt _ _ _ _ hp) hc)

#print axioms translate_equation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
