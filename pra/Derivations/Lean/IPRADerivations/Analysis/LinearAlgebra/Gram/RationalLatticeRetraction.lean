import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeInverseDecision

/-! # Restriction to a split summand of a modular lattice

If P B is the identity and X commutes with the projector B P,
the matrix P X B acts on the summand and its inverse is obtained
by restricting the inverse of X. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C P X Y p a b c d : PTm n}

theorem rectKey_assoc (hp : Γ ⊢[PRAAx] le one p) (x : Γ ⊢[PRAAx] integerRect A a b)
    (y : Γ ⊢[PRAAx] integerRect B b c) (z : Γ ⊢[PRAAx] integerRect C c d) :
    Γ ⊢[PRAAx] rectKey (matMul (matMul A B a b c) C a c d) a d p ≐
      rectKey (matMul A (matMul B C b c d) a b d) a d p :=
  rectKey_congr hp (integer_mul (integer_mul x y) z) (integer_mul x (integer_mul y z))
    (matMul_assoc _ _ _ _ _ _ _)

theorem rectKey_id_left (hp : Γ ⊢[PRAAx] le one p) (x : Γ ⊢[PRAAx] integerRect A a b) :
    Γ ⊢[PRAAx] rectKey (matMul (identityMat a) A a a b) a b p ≐ rectKey A a b p :=
  rectKey_congr hp (integer_mul (integer_identity _) x) x (matMul_id_left _ _ _)

theorem rectKey_id_right (hp : Γ ⊢[PRAAx] le one p) (x : Γ ⊢[PRAAx] integerRect A a b) :
    Γ ⊢[PRAAx] rectKey (matMul A (identityMat b) a b b) a b p ≐ rectKey A a b p :=
  rectKey_congr hp (integer_mul x (integer_identity _)) x (matMul_id_right _ _ _)

def retraction (B P p a d : PTm n) :=
  integerRect B a d ⋏ integerRect P d a ⋏
    rectKey (matMul P B d a d) d d p ≐ rectKey (identityMat d) d d p

def commutes (X E p a : PTm n) :=
  rectKey (matMul X E a a a) a a p ≐ rectKey (matMul E X a a a) a a p

def restrictTo (B P X a d : PTm n) := matMul P (matMul X B a a d) d a d

ipra_subst retraction [subst_integerRect,subst_rectKey,subst_matMul,subst_identityMat]
ipra_subst commutes [subst_rectKey,subst_matMul]
ipra_subst restrictTo [subst_matMul]

theorem restrict_integer (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) :
    Γ ⊢[PRAAx] integerRect (restrictTo B P X a d) d d :=
  integer_mul r.andE₂.andE₁ (integer_mul x r.andE₁)

theorem restrict_basis (hp : Γ ⊢[PRAAx] le one p) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (e : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a) :
    Γ ⊢[PRAAx] rectKey (matMul B (restrictTo B P X a d) a d d) a d p ≐
      rectKey (matMul X B a a d) a d p := by
  unfold retraction at r
  ipra_rcases r as ⟨u,v,h⟩
  have proj := integer_mul u v
  have fixed := (rectKey_assoc hp u v u).eqTrans
    ((rectKey_mul_left hp u (integer_mul v u) (integer_identity d) h).eqTrans (rectKey_id_right hp u))
  exact (rectKey_assoc hp u v (integer_mul x u)).eqSymm.eqTrans
    ((rectKey_assoc hp proj x u).eqSymm.eqTrans
      ((rectKey_mul_right hp (integer_mul proj x) (integer_mul x proj) u e.eqSymm).eqTrans
        ((rectKey_assoc hp x proj u).eqTrans (rectKey_mul_left hp x (integer_mul proj u) u fixed))))

theorem restrict_projection (hp : Γ ⊢[PRAAx] le one p) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (e : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a) :
    Γ ⊢[PRAAx] rectKey (matMul (restrictTo B P X a d) P d d a) d a p ≐
      rectKey (matMul P X d a a) d a p := by
  unfold retraction at r
  ipra_rcases r as ⟨u,v,h⟩
  have proj := integer_mul u v
  have fixed := (rectKey_assoc hp v u v).eqSymm.eqTrans
    ((rectKey_mul_right hp (integer_mul v u) (integer_identity d) v h).eqTrans (rectKey_id_left hp v))
  have swap := (rectKey_assoc hp x u v).eqTrans e
  exact (rectKey_assoc hp v (integer_mul x u) v).eqTrans
    ((rectKey_mul_left hp v (integer_mul (integer_mul x u) v) (integer_mul proj x) swap).eqTrans
      ((rectKey_assoc hp v proj x).eqSymm.eqTrans (rectKey_mul_right hp (integer_mul v proj) v x fixed)))

theorem restrict_inverse (hp : Γ ⊢[PRAAx] le one p) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (y : Γ ⊢[PRAAx] integerRect Y a a)
    (e : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a) (u : Γ ⊢[PRAAx] twoSided X Y p a) :
    Γ ⊢[PRAAx] twoSided (restrictTo B P X a d) (restrictTo B P Y a d) p d := by
  have b := r.andE₁
  have v := r.andE₂.andE₁
  have w := restrict_integer r x
  have xy := (rectKey_assoc hp x y b).eqSymm.eqTrans
    ((rectKey_mul_right hp (integer_mul x y) (integer_identity a) b u.andE₁).eqTrans (rectKey_id_left hp b))
  have yx := (rectKey_assoc hp y x b).eqSymm.eqTrans
    ((rectKey_mul_right hp (integer_mul y x) (integer_identity a) b u.andE₂).eqTrans (rectKey_id_left hp b))
  refine .andI ?_ ?_
  · exact (rectKey_assoc hp w v (integer_mul y b)).eqSymm.eqTrans
      ((rectKey_mul_right hp (integer_mul w v) (integer_mul v x) (integer_mul y b)
        (restrict_projection hp r x e)).eqTrans
        ((rectKey_assoc hp v x (integer_mul y b)).eqTrans
          ((rectKey_mul_left hp v (integer_mul x (integer_mul y b)) b xy).eqTrans r.andE₂.andE₂)))
  have back := (rectKey_assoc hp y b w).eqTrans
    ((rectKey_mul_left hp y (integer_mul b w) (integer_mul x b) (restrict_basis hp r x e)).eqTrans yx)
  exact (rectKey_assoc hp v (integer_mul y b) w).eqTrans
    ((rectKey_mul_left hp v (integer_mul (integer_mul y b) w) b back).eqTrans r.andE₂.andE₂)

theorem restrict_unit (hp : Γ ⊢[PRAAx] le one p) (r : Γ ⊢[PRAAx] retraction B P p a d)
    (x : Γ ⊢[PRAAx] integerRect X a a) (e : Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a)
    (u : Γ ⊢[PRAAx] unitAt X p a) : Γ ⊢[PRAAx] unitAt (restrictTo B P X a d) p d := by
  have y := inverseCandidate_integer (Γ := Γ) X p a
  exact inverse_of_twoSided hp (restrict_integer r x) (restrict_integer r y) (restrict_inverse hp r x y e u)

#print axioms restrict_unit

end LeanProofs.IPRA.Analysis.RationalLatticeBox
