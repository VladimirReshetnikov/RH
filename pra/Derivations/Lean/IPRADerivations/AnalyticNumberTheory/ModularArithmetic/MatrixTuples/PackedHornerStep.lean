import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedNaturalScalar
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra

/-! # One Horner step on upper triangular blocks

The off-diagonal recurrence propagates W Z + X H = U X + Z T
while Horner evaluation proceeds independently on W and T. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t W X T Z U H : PTm n}

def hornerStep (p m W U h : PTm n) := add p m m (mul p m m m W U) (scalarMatrix p m h)

def dividedStep (p m t W X Z H : PTm n) :=
  add p m t (mul p m m t W Z) (mul p m t t X H)

ipra_subst hornerStep [subst_add,subst_mul,subst_scalarMatrix]
ipra_subst dividedStep [subst_add,subst_mul]

theorem hornerStep_commute (h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (e : Γ ⊢[PRAAx] mul p t t t T H ≐ mul p t t t H T) :
    Γ ⊢[PRAAx] mul p t t t T (hornerStep p t T H h) ≐
      mul p t t t (hornerStep p t T H h) T := by
  have u := le_trans Common.one_le_two hp
  unfold hornerStep
  refine (mul_add _ _ _ _ _ _ u).eqTrans (Prf.eqTrans ?_ (add_mul _ _ _ _ _ _ u).eqSymm)
  exact add_eq p t t ((mul_eq p t t t (.eqRefl T) e).eqTrans (mul_assoc _ _ _ _ _ _ _ u).eqSymm)
    (scalarMatrix_slide h hp ht).eqSymm

theorem dividedStep_commute (h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m t))
    (e : Γ ⊢[PRAAx] add p m t (mul p m m t W Z) (mul p m t t X H) ≐
      add p m t (mul p m m t U X) (mul p m t t Z T))
    (c : Γ ⊢[PRAAx] mul p t t t T H ≐ mul p t t t H T) :
    Γ ⊢[PRAAx] add p m t (mul p m m t W (dividedStep p m t W X Z H))
        (mul p m t t X (hornerStep p t T H h)) ≐
      add p m t (mul p m m t (hornerStep p m W U h) X)
        (mul p m t t (dividedStep p m t W X Z H) T) := by
  have u := le_trans Common.one_le_two hp
  have l := (mul_eq p m m t (.eqRefl W) e).eqTrans ((mul_add _ _ _ _ _ _ u).eqTrans
    (add_eq p m t (mul_assoc m m m t W U X u).eqSymm (mul_assoc m m t t W Z T u).eqSymm))
  have r := (mul_add m t t X (mul p t t t T H) (scalarMatrix p t h) u).eqTrans
    (add_eq p m t ((mul_eq p m t t (.eqRefl X) c).eqTrans (mul_assoc m t t t X H T u).eqSymm)
      (scalarMatrix_slide h hp hx).eqSymm)
  unfold dividedStep hornerStep
  exact (add_eq p m t l (r.eqTrans (add_comm _ _ _ _ u))).eqTrans
    ((add_exchange _ _ _ _ _ _ u).eqTrans
      (add_eq p m t (add_mul _ _ _ _ _ _ u).eqSymm (add_mul _ _ _ _ _ _ u).eqSymm))

#print axioms hornerStep_commute
#print axioms dividedStep_commute

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
