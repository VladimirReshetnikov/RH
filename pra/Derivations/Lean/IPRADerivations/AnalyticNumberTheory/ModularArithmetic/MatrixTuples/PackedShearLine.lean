import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearTransportProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTwistConjugation

/-! # Varying a line shear on an invariant cyclic summand and its complement -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k l t q D T X Y Z K J A : PTm n}

theorem shear_line (D : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (hz : Γ ⊢[PRAAx] lt Z (size p k t)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) (hy : Γ ⊢[PRAAx] lt Y (size p one t)) :
    let E := mul p k k k D (shear p k l X)
    Γ ⊢[PRAAx] mul p N N N (triangular p N k t D Z T) (shear p N q (horizontal p one l X Y)) ≐
      triangular p N k t E (lineBlock p k l t E Z Y) T := by
  have u := le_trans Common.one_le_two hp
  have a := (mul_assoc k k k t D (shear p k l X) (vertical p one l t Y zero) u).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (shear_fix_top _ hp hk hy))
  exact (mul_eq _ _ _ _ (.eqRefl _) (shear_split Y hp hn hk hq hx)).eqTrans
    ((triangular_product _ _ _ _ _ _ hp hn).eqTrans
      (triangular_eq _ _ _ _ (.eqRefl _) (add_eq _ _ _ a.eqSymm (mul_unit hp hz)) (mul_unit hp ht)))

theorem transportShear_line (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (hz : Γ ⊢[PRAAx] lt Z (size p k t)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (b : Γ ⊢[PRAAx] basisChange p N K J) (h : Γ ⊢[PRAAx] fixesFirst p N K)
    (e : Γ ⊢[PRAAx] conjugate p N K J A ≐ triangular p N k t D Z T)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) (hy : Γ ⊢[PRAAx] lt Y (size p one t)) :
    let E := mul p k k k D (shear p k l X)
    let W := transportShear p N q J K (horizontal p one l X Y)
    Γ ⊢[PRAAx] conjugate p N K J (mul p N N N A (shear p N q W)) ≐
      triangular p N k t E (lineBlock p k l t E Z Y) T :=
  (transportShear_product _ _ hp (shear_width hn hk hq) b h).eqTrans
    ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (shear_line _ hp hn hk hq hz ht hx hy))

#print axioms shear_line
#print axioms transportShear_line

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
