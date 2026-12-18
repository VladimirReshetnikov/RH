import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Factoring a matrix through a split frame

For a frame M with left inverse L, the residual projection I − M L
vanishes on M. Vanishing on V gives a factorization V = M (L V).
When both maps intertwine, the factor L V also intertwines. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l d M L V B T C A X Y : PTm n}

def residual (p t l M L : PTm n) := sub p t t (unit p t) (mul p t l t M L)

ipra_subst residual [subst_sub,subst_unit,subst_mul]

theorem residual_lt (t l M L : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (residual p t l M L) (size p t t) := sub_lt _ _ _ _ hp

theorem frame_cancel (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (hx : Γ ⊢[PRAAx] lt X (size p l d)) (hy : Γ ⊢[PRAAx] lt Y (size p l d))
    (e : Γ ⊢[PRAAx] mul p t l d M X ≐ mul p t l d M Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have h := le_trans Common.one_le_two hp
  refine (unit_mul hp hx).eqSymm.eqTrans ((mul_eq _ _ _ _ hl.eqSymm (.eqRefl _)).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ h).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ h).eqSymm.eqTrans ((mul_eq _ _ _ _ hl (.eqRefl _)).eqTrans (unit_mul hp hy))))

theorem residual_decompose (l M L : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] add p t d (mul p t l d M (mul p l t d L V))
      (mul p t t d (residual p t l M L) V) ≐ V := by
  have h := le_trans Common.one_le_two hp
  exact (add_eq _ _ _ (mul_assoc _ _ _ _ _ _ _ h).eqSymm (.eqRefl _)).eqTrans
    ((add_mul _ _ _ _ _ _ h).eqSymm.eqTrans ((mul_eq _ _ _ _
      (add_sub_left _ h (unit_lt _ h)) (.eqRefl _)).eqTrans (unit_mul hp hv)))

theorem residual_kills (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) :
    Γ ⊢[PRAAx] mul p t t l (residual p t l M L) M ≐ zero := by
  have h := le_trans Common.one_le_two hp
  have a := (mul_eq _ _ _ _ (.eqRefl M) hl).eqTrans (mul_unit hp hm)
  refine add_cancel (C := M) h (mul_lt _ _ _ _ _ h) (zero_lt _ _ h) ?_
  exact (add_comm _ _ _ _ h).eqTrans ((add_eq _ _ _ a.eqSymm (.eqRefl _)).eqTrans
    ((residual_decompose _ _ _ hp hm).eqTrans ((add_zero h hm).eqSymm.eqTrans (add_comm _ _ _ _ h))))

theorem residual_factor (hp : Γ ⊢[PRAAx] le two p) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] mul p t t d (residual p t l M L) V ≐ zero) :
    Γ ⊢[PRAAx] mul p t l d M (mul p l t d L V) ≐ V := by
  have h := le_trans Common.one_le_two hp
  exact (add_zero h (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans
    ((add_eq _ _ _ (.eqRefl _) e.eqSymm).eqTrans (residual_decompose _ _ _ hp hv))

theorem factor_intertwines (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (hm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (hv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B)
    (e : Γ ⊢[PRAAx] mul p t l d M A ≐ V) :
    Γ ⊢[PRAAx] mul p l l d C A ≐ mul p l d d A B := by
  have h := le_trans Common.one_le_two hp
  refine frame_cancel hp hl (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) ?_
  refine (mul_assoc _ _ _ _ _ _ _ h).eqSymm.eqTrans
    ((mul_eq _ _ _ _ hm.eqSymm (.eqRefl _)).eqTrans ((mul_assoc _ _ _ _ _ _ _ h).eqTrans ?_))
  exact (mul_eq _ _ _ _ (.eqRefl _) e).eqTrans
    (hv.eqTrans ((mul_eq _ _ _ _ e.eqSymm (.eqRefl _)).eqTrans (mul_assoc _ _ _ _ _ _ _ h)))

#print axioms residual_kills
#print axioms residual_factor
#print axioms factor_intertwines

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
