import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelSpan

/-! # Factoring a map through the quotient by a split kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d k l s A D W V X Y : PTm n}

theorem horizontal_basis_ext (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] d ≐ k+l) (hv : Γ ⊢[PRAAx] lt V (size p d k)) (hw : Γ ⊢[PRAAx] lt W (size p d l))
    (b : Γ ⊢[PRAAx] frameTest p d d (horizontal p d k V W) ≐ one)
    (hx : Γ ⊢[PRAAx] lt X (size p s d)) (hy : Γ ⊢[PRAAx] lt Y (size p s d))
    (v : Γ ⊢[PRAAx] mul p s d k X V ≐ mul p s d k Y V)
    (w : Γ ⊢[PRAAx] mul p s d l X W ≐ mul p s d l Y W) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have q := reverse_inverse hp (horizontal_lt h hv hw) (frameInverse_spec b).andE₂
  have e := (mul_horizontal s X hp h hv hw).eqTrans
    ((horizontal_eq _ _ _ v w).eqTrans (mul_horizontal s Y hp h hv hw).eqSymm)
  exact (mul_restore hp q hx).eqSymm.eqTrans
    ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (mul_restore hp q hy))

def fromImage (p m d s l A D W : PTm n) :=
  mul p s l m (mul p s d l D W) (frameInverse p m l (mul p m d l A W))

ipra_subst fromImage [subst_mul,subst_frameInverse]

theorem kernel_factor (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] d ≐ k+l) (hv : Γ ⊢[PRAAx] lt V (size p d k)) (hw : Γ ⊢[PRAAx] lt W (size p d l))
    (b : Γ ⊢[PRAAx] frameTest p d d (horizontal p d k V W) ≐ one)
    (a : Γ ⊢[PRAAx] frameTest p m l (mul p m d l A W) ≐ one)
    (v : Γ ⊢[PRAAx] mul p m d k A V ≐ zero)
    (hd : Γ ⊢[PRAAx] lt D (size p s d)) (e : Γ ⊢[PRAAx] mul p s d k D V ≐ zero) :
    Γ ⊢[PRAAx] mul p s m d (fromImage p m d s l A D W) A ≐ D := by
  have u := le_trans Common.one_le_two hp
  refine horizontal_basis_ext hp h hv hw b (mul_lt _ _ _ _ _ u) hd ?_ ?_
  · exact (mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) v).eqTrans ((mul_zero _ _ _ _ u).eqTrans e.eqSymm))
  refine (mul_assoc _ _ _ _ _ _ _ u).eqTrans ((mul_assoc _ _ _ _ _ _ _ u).eqTrans ?_)
  exact (mul_eq _ _ _ _ (.eqRefl _) (frameInverse_spec a).andE₂).eqTrans
    (mul_unit hp (mul_lt _ _ _ _ _ u))

#print axioms horizontal_basis_ext
#print axioms kernel_factor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
