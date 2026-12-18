import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRetraction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizer

/-! # The fixed columns and dual rows of an invariant summand

The two families of constraints come from the same frame Z.
The dual family uses the preserved form and needs no inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P X U G Z R p a d t : PTm n}

def pairedRows (G Z a t : PTm n) := matMul (transpose Z a t) G t a a

def fixesRows (R X p a t : PTm n) :=
  rectKey (matMul R X t a a) t a p ≐ rectKey R t a p

ipra_subst pairedRows [subst_matMul,subst_transpose]
ipra_subst fixesRows [subst_rectKey,subst_matMul]

theorem pairedRows_integer (g : Γ ⊢[PRAAx] integerRect G a a) (z : Γ ⊢[PRAAx] integerRect Z a t) :
    Γ ⊢[PRAAx] integerRect (pairedRows G Z a t) t a :=
  integer_mul (integer_transpose z) g

theorem rectKey_transpose_mul (hp : Γ ⊢[PRAAx] le one p) (x : Γ ⊢[PRAAx] integerRect X a d)
    (z : Γ ⊢[PRAAx] integerRect Z d t) :
    Γ ⊢[PRAAx] rectKey (transpose (matMul X Z a d t) a t) t a p ≐
      rectKey (matMul (transpose Z d t) (transpose X a d) t d a) t a p :=
  rectKey_congr hp (integer_transpose (integer_mul x z)) (integer_mul (integer_transpose z)
    (integer_transpose x)) (transpose_matMul _ _ _ _ _)

theorem paired_transport (hp : Γ ⊢[PRAAx] le one p) (g : Γ ⊢[PRAAx] integerRect G a a)
    (x : Γ ⊢[PRAAx] integerRect X a a) (z : Γ ⊢[PRAAx] integerRect Z a t)
    (e : Γ ⊢[PRAAx] preservesForm G X p a) :
    Γ ⊢[PRAAx] rectKey (matMul (pairedRows G (matMul X Z a a t) a t) X t a a) t a p ≐
      rectKey (pairedRows G Z a t) t a p := by
  have zx := integer_transpose (integer_mul x z)
  have xt := integer_transpose x
  have zt := integer_transpose z
  have xg := integer_mul xt g
  have lhs := (rectKey_mul_right hp zx (integer_mul zt xt) g (rectKey_transpose_mul hp x z)).eqTrans
    (rectKey_assoc hp zt xt g)
  exact (rectKey_mul_right hp (integer_mul zx g) (integer_mul zt xg) x lhs).eqTrans
    ((rectKey_assoc hp zt xg x).eqTrans (rectKey_mul_left hp zt (integer_mul xg x) g e))

theorem fixes_paired (hp : Γ ⊢[PRAAx] le one p) (g : Γ ⊢[PRAAx] integerRect G a a)
    (x : Γ ⊢[PRAAx] integerRect X a a) (z : Γ ⊢[PRAAx] integerRect Z a t)
    (e : Γ ⊢[PRAAx] preservesForm G X p a) (f : Γ ⊢[PRAAx] fixesColumns Z X p a t) :
    Γ ⊢[PRAAx] fixesRows (pairedRows G Z a t) X p a t := by
  have y := integer_mul x z
  have same := rectKey_mul_right hp (integer_transpose y) (integer_transpose z) g
    (rectKey_transpose hp y z f)
  exact (rectKey_mul_right hp (pairedRows_integer g z) (pairedRows_integer g y) x same.eqSymm).eqTrans
    (paired_transport hp g x z e)

theorem fixesRows_transpose (hp : Γ ⊢[PRAAx] le one p)
    (x : Γ ⊢[PRAAx] integerRect X a a) (u : Γ ⊢[PRAAx] integerRect R t a)
    (h : Γ ⊢[PRAAx] fixesRows R X p a t) :
    Γ ⊢[PRAAx] fixesColumns (transpose R t a) (transpose X a a) p a t :=
  (rectKey_transpose_mul hp u x).eqSymm.eqTrans (rectKey_transpose hp (integer_mul u x) u h)

theorem restrict_columns (hp : Γ ⊢[PRAAx] le one p) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (z : Γ ⊢[PRAAx] integerRect Z a t)
    (e : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a) (f : Γ ⊢[PRAAx] fixesColumns Z X p a t) :
    Γ ⊢[PRAAx] fixesColumns (matMul P Z d a t) (restrictTo B P X a d) p d t := by
  have v := r.andE₂.andE₁
  have w := restrict_integer r x
  exact (rectKey_assoc hp w v z).eqSymm.eqTrans
    ((rectKey_mul_right hp (integer_mul w v) (integer_mul v x) z (restrict_projection hp r x e)).eqTrans
      ((rectKey_assoc hp v x z).eqTrans (rectKey_mul_left hp v (integer_mul x z) z f)))

theorem restrict_rows (hp : Γ ⊢[PRAAx] le one p) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (u : Γ ⊢[PRAAx] integerRect R t a)
    (e : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a) (f : Γ ⊢[PRAAx] fixesRows R X p a t) :
    Γ ⊢[PRAAx] fixesRows (matMul R B t a d) (restrictTo B P X a d) p d t := by
  have b := r.andE₁
  have w := restrict_integer r x
  exact (rectKey_assoc hp u b w).eqTrans
    ((rectKey_mul_left hp u (integer_mul b w) (integer_mul x b) (restrict_basis hp r x e)).eqTrans
      ((rectKey_assoc hp u x b).eqSymm.eqTrans (rectKey_mul_right hp (integer_mul u x) u b f)))

#print axioms fixes_paired
#print axioms restrict_columns
#print axioms restrict_rows

end LeanProofs.IPRA.Analysis.RationalLatticeBox
