import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrefixMeet
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFrame

/-! # Radicals with arbitrary image frames -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b k s t A P J R X V Z U L : PTm n}

/-- The elementary unipotent associated to two linear maps with R J = 0. -/
def frameShear (p N k J R : PTm n) :=
  add p N N (unit p N) (mul p N k N J R)

ipra_subst frameShear [subst_add,subst_unit,subst_mul]

theorem frameShear_lt (N k J R : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (frameShear p N k J R) (size p N N) := add_lt _ _ _ _ hp

theorem mul_frameShear (k J R : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p s N)) :
    Γ ⊢[PRAAx] mul p s N N A (frameShear p N k J R) ≐
      add p s N A (mul p s k N (mul p s N k A J) R) := by
  have u := le_trans Common.one_le_two hp
  exact (mul_add _ _ _ _ _ _ u).eqTrans (add_eq _ _ _ (mul_unit hp ha) (mul_assoc _ _ _ _ _ _ _ u).eqSymm)

theorem frameShear_mul (k J R : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N s)) :
    Γ ⊢[PRAAx] mul p N N s (frameShear p N k J R) A ≐
      add p N s A (mul p N k s J (mul p k N s R A)) := by
  have u := le_trans Common.one_le_two hp
  exact (add_mul _ _ _ _ _ _ u).eqTrans (add_eq _ _ _ (unit_mul hp ha) (mul_assoc _ _ _ _ _ _ _ u))

theorem frameShear_fixed (J : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N s)) (h : Γ ⊢[PRAAx] mul p k N s R A ≐ zero) :
    Γ ⊢[PRAAx] mul p N N s (frameShear p N k J R) A ≐ A := by
  have u := le_trans Common.one_le_two hp
  exact (frameShear_mul _ _ _ hp ha).eqTrans ((add_eq _ _ _ (.eqRefl _)
    ((mul_eq _ _ _ _ (.eqRefl _) h).eqTrans (mul_zero _ _ _ _ u))).eqTrans (add_zero u ha))

theorem frameShear_kernel (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] lt R (size p k N)) (h : Γ ⊢[PRAAx] mul p k N k R J ≐ zero)
    (hx : Γ ⊢[PRAAx] lt X (size p N one))
    (e : Γ ⊢[PRAAx] mul p N N one (frameShear p N k J R) X ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  have u := le_trans Common.one_le_two hp
  have r := (mul_frameShear k J R hp hr).eqTrans ((add_eq _ _ _ (.eqRefl _)
    ((mul_eq _ _ _ _ h (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ u))).eqTrans (add_zero u hr))
  have q := (mul_eq _ _ _ _ r.eqSymm (.eqRefl X)).eqTrans ((mul_assoc _ _ _ _ _ _ _ u).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans (mul_zero _ _ _ _ u)))
  exact (frameShear_fixed J hp hx q).eqSymm.eqTrans e

theorem through_kills (V X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] mul p s N k Z J ≐ zero) :
    Γ ⊢[PRAAx] mul p k N k (through p k a s N V X Z) J ≐ zero := by
  refine (mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) ?_).eqTrans
    (mul_zero _ _ _ _ hp))
  exact (mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) h).eqTrans
    (mul_zero _ _ _ _ hp))

theorem frameShear_through (X Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (v : Γ ⊢[PRAAx] mul p N k a (mul p N N k A P) V ≐ J) :
    Γ ⊢[PRAAx] mul p N N N A (frameShear p N k P (through p k a s N V X Z)) ≐
      add p N N A (mul p N s N (mul p N a s J X) Z) :=
  (mul_frameShear _ _ _ hp ha).eqTrans
    (add_eq _ _ _ (.eqRefl _) (mul_through _ _ _ _ (le_trans Common.one_le_two hp) v))

theorem blockShear_frameShear (X Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (u : Γ ⊢[PRAAx] mul p N b a (headIn p b t) U ≐ J)
    (v : Γ ⊢[PRAAx] mul p N k a (mul p N N k A P) V ≐ J) :
    let G := mul p N N N (blockShear p N b t L) A
    Γ ⊢[PRAAx] mul p N N N (blockShear p N b t L)
      (mul p N N N A (frameShear p N k P (through p k a s N V X Z))) ≐
      add p N N G (mul p N s N (mul p N a s J X) Z) := by
  have f := le_trans Common.one_le_two hp
  refine (mul_assoc _ _ _ _ _ _ _ f).eqSymm.eqTrans
    (frameShear_through _ _ hp (mul_lt _ _ _ _ _ f) ?_)
  exact (mul_eq _ _ _ _ (mul_assoc _ _ _ _ _ _ _ f) (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ f).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) v).eqTrans
      (meet_fixed L hp hb u)))

#print axioms blockShear_frameShear
#print axioms frameShear_fixed
#print axioms frameShear_kernel
#print axioms through_kills

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
