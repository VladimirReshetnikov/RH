import IPRADerivations.Algebra.QuadraticBlockAdjoint
import IPRADerivations.Algebra.QuadraticGramInverse

/-! # Composition of scaled adjoints over a quadratic order

The relations A* G = e G B and C* G = f G D imply
(A C)* G = (e f) G (D B). Neither scale has to be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledAdjointEntry (A B G : QBody) (a b e : ZT n) (N x y g i j : PTm n) :=
  QT.eqFm (product (conjugateTranspose A) G a b N i j (conjArgs b x) g)
    (scale e (product G B a b N i j g y))

def scaledAdjointRow (A B G : QBody) (a b e : ZT n) (N x y g i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scaledAdjointEntry A B G (liftZ a) (liftZ b) (liftZ e) (Syn.shift N)
      (Syn.shift x) (Syn.shift y) (Syn.shift g) (Syn.shift i) (var 0))

def scaledAdjoint (A B G : QBody) (a b e : ZT n) (N x y g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    scaledAdjointRow A B G (liftZ a) (liftZ b) (liftZ e) (Syn.shift N)
      (Syn.shift x) (Syn.shift y) (Syn.shift g) (var 0))

ipra_subst mulArgs [subst_args,subst_pairT]
ipra_subst scaledAdjointEntry [QT.eqFm,scale,product,sum,termArgs,ZT.subst_eq,ZT.subst_mul,
  ZB.subst_sum,subst_args,subst_pairT,subst_conjArgs]
ipra_subst scaledAdjointRow [subst_scaledAdjointEntry,liftZ,ZT.subst_up_shift]
ipra_subst scaledAdjoint [subst_scaledAdjointRow,liftZ,ZT.subst_up_shift]

theorem scaled_adjoint_at (A B G : QBody) (a b e : ZT n) (N x y g i j : PTm n)
    (ha : Γ ⊢[PRAAx] scaledAdjoint A B G a b e N x y g)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] QT.eqFm (product (conjugateTranspose A) G a b N i j (conjArgs b x) g)
      (scale e (product G B a b N i j g y)) := by
  change Γ ⊢[PRAAx] scaledAdjointEntry A B G a b e N x y g i j
  ipra_elim ha at i with [hi] using [scaledAdjoint,subst_scaledAdjointRow,liftZ,ZT.subst_inst_shift]
    at j with [hj] using [scaledAdjointRow,subst_scaledAdjointEntry,liftZ,ZT.subst_inst_shift]

theorem scaled_adjoint_mul_at (A B C D G : QBody) (a b e f : ZT n) (N x y u v g i j : PTm n)
    (ha : Γ ⊢[PRAAx] scaledAdjoint A B G a b e N x y g)
    (hc : Γ ⊢[PRAAx] scaledAdjoint C D G a b f N u v g)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] scaledAdjointEntry (A.mul C) (D.mul B) G a b (e*f) N
      (mulArgs a b N x u) (mulArgs a b N v y) g i j := by
  let X := conjugateTranspose A
  let Y := conjugateTranspose C
  refine qt_trans (product_left _ (Y.mul X) G a b N i i j _
    (mulArgs a b N (conjArgs b u) (conjArgs b x)) g (.allImpI ?_)) ?_
  · simp only [Syn.shift,subst_conjArgs,subst_mulArgs]
    ipra_scope k sh Δ
    exact adjoint_mul_at A C (liftZ a) (liftZ b) (sh N) k (sh i) (sh x) (sh u)
  refine qt_trans (qt_symm (product_assoc Y X G a b N N i j (conjArgs b u) (conjArgs b x) g)) ?_
  refine qt_trans (product_scale_right Y (X.mul G) (G.mul B) a b e N i j _ _
    (mulArgs a b N g y) ?_) (qt_trans (qt_scale e ?_) (scale_product e f _))
  · ipra_enter [hk] with [ha,hj] using [subst_scaledAdjoint,subst_mulArgs,subst_conjArgs]
    ipra_scope k sh Δ
    exact qt_trans (mul_at X G (liftZ a) (liftZ b) (sh N) k (sh j) (conjArgs (liftZ b) (sh x)) (sh g))
      (qt_trans (scaled_adjoint_at A B G _ _ _ _ _ _ _ _ _ ha hk hj)
        (qt_scale _ (qt_symm (mul_at G B _ _ _ _ _ _ _))))
  refine qt_trans (product_assoc Y G B a b N N i j (conjArgs b u) g y)
    (qt_trans (product_scale_left (Y.mul G) B (G.mul D) a b f N i j _ _
      (mulArgs a b N g v) ?_) (qt_scale f (qt_symm (product_assoc G D B a b N N i j g v y))))
  ipra_enter [hk] with [hc,hi] using [subst_scaledAdjoint,subst_mulArgs,subst_conjArgs]
  ipra_scope k sh Δ
  exact qt_trans (mul_at Y G (liftZ a) (liftZ b) (sh N) (sh i) k (conjArgs (liftZ b) (sh u)) (sh g))
    (qt_trans (scaled_adjoint_at C D G _ _ _ _ _ _ _ _ _ hc hi hk)
      (qt_scale _ (qt_symm (mul_at G D _ _ _ _ _ _ _))))

theorem scaled_adjoint_mul (A B C D G : QBody) (a b e f : ZT n) (N x y u v g : PTm n)
    (ha : Γ ⊢[PRAAx] scaledAdjoint A B G a b e N x y g)
    (hc : Γ ⊢[PRAAx] scaledAdjoint C D G a b f N u v g) :
    Γ ⊢[PRAAx] scaledAdjoint (A.mul C) (D.mul B) G a b (e*f) N
      (mulArgs a b N x u) (mulArgs a b N v y) g := by
  unfold scaledAdjoint scaledAdjointRow
  ipra_enter [hi,hj] with [ha,hc] using [subst_scaledAdjoint,subst_mulArgs,liftZ,ZT.subst_mul]
  exact scaled_adjoint_mul_at A B C D G _ _ _ _ _ _ _ _ _ _ _ _ ha hc hi hj

#print axioms subst_mulArgs
#print axioms subst_scaledAdjointEntry
#print axioms subst_scaledAdjointRow
#print axioms subst_scaledAdjoint
#print axioms scaled_adjoint_at
#print axioms scaled_adjoint_mul_at
#print axioms scaled_adjoint_mul

end LeanProofs.IPRA.QBody
