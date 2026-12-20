import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.Division
import IPRADerivations.Core.LogicTactics

/-! # Equality of indices in a rectangular array -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BlockCoordinates

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two equal block addresses determine the same block and the same bounded offset. -/
theorem unpack_label {N X Y U V : PTm n} (u : Γ ⊢[PRAAx] lt U N) (v : Γ ⊢[PRAAx] lt V N)
    (h : Γ ⊢[PRAAx] X*N+U ≐ Y*N+V) : Γ ⊢[PRAAx] X ≐ Y ⋏ U ≐ V :=
  euclid_unique ((congrAdd (mul_comm _ X) (.eqRefl _)).eqTrans
    (h.eqTrans (congrAdd (mul_comm Y _) (.eqRefl _)))) u v

theorem address (t ℓ m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] eqb (t*m+i) (ℓ*m+j) ≐ eqb t ℓ*eqb i j := by
  ipra_rcases eq_or_ne (t*m+i) (ℓ*m+j) as hit | miss with [hi,hj]
  · have a := unpack_label hi hj hit
    ipra_rw [eqb_of_eq hit,eqb_of_eq a.andE₁,eqb_of_eq a.andE₂,one_mul]
  · ipra_rw [eqb_of_ne miss]
    ipra_rcases eq_or_ne t ℓ as yes | no with [miss]
    · have v : (t ≐ ℓ) :: neg (t*m+i ≐ ℓ*m+j) :: Γ ⊢[PRAAx] neg (i ≐ j) :=
        .impI (miss.wk.impE (congrAdd (congrMul yes.wk (.eqRefl _)) Prf.hyp0))
      ipra_rw [eqb_of_ne v,mul_zero]
    · ipra_rw [eqb_of_ne no,zero_mul]

theorem coordinate (i m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] i ≐ quo i m*m+rem i m :=
  (div_mod_at (Common.pos_of_one_le hm)).andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))

theorem coordinates (i j m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] eqb i j ≐ eqb (quo i m) (quo j m)*eqb (rem i m) (rem j m) := by
  have p := Common.pos_of_one_le hm
  refine Prf.eqTrans ?_ (address (quo i m) (quo j m) m (rem i m) (rem j m)
    (div_mod_at p).andE₂ (div_mod_at p).andE₂)
  exact Common.congrEqb (coordinate _ _ hm) (coordinate _ _ hm)

#print axioms unpack_label
#print axioms address
#print axioms coordinates

end LeanProofs.IPRA.Foundations.BlockCoordinates
