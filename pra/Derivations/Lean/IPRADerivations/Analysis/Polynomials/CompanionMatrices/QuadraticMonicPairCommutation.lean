import IPRADerivations.Algebra.QuadraticIntegerColumn
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicCommutation

/-! # Commutation for two quadratic actions of a monic quotient

Split the first matrix into its two scalar components. Each represents
a polynomial action modulo the same monic polynomial as the second
matrix, so scalar commutation applies twice. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.QuadraticMonicBlocks

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (image pairDot)
open LeanProofs.IPRA.QBody
open RationalMonicAction (action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dot_zero (f : ZB) (m x y : PTm n) :
    ZT.toZ Γ (ZB.dot f 0 m x y) = 0 := by
  refine ZB.toZ_sum_zero_of_all (ZB.dotBody f 0) m (pairT x y) (.allImpI ?_)
  rw [shift_pairT]
  exact ZT.eq_trans (ZB.dot_at _ _ _ _ _) (by ipra_lc [ZB.val_zero])

private theorem scalar_product (R : ZB) (B : QBody) (a b : ZT n) (m h l x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product (integerMatrix R) B a b m h l x y)
      (pairDot B.transpose.re B.transpose.im R m (pairT l y) (pairT h x)) := by
  refine qt_trans (product_image _ _ _ _ _ _ _ _ _) (.andI ?_ ?_) <;> apply ZT.derive <;>
    simp [integerMatrix,image,pairDot,QT.add,QT.mul,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,dot_zero]

private def combine (a b : ZT n) (u v : QT n) :=
  QT.add u (QT.mul a b ⟨ZT.ofNat zero,ZT.ofNat one⟩ v)

private theorem combine_congr (a b : ZT n) {u v r s : QT n}
    (h : Γ ⊢[PRAAx] QT.eqFm u r) (g : Γ ⊢[PRAAx] QT.eqFm v s) :
    Γ ⊢[PRAAx] QT.eqFm (combine a b u v) (combine a b r s) := by
  apply QT.derive a b
  simp only [combine,QT.toQ_add,QT.toQ_mul,QT.toQ_eq _ _ h,QT.toQ_eq _ _ g]

private theorem split_first (A B : QBody) (a b : ZT n) (m h l x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b m h l x y)
      (combine a b (product (integerMatrix A.re) B a b m h l x y)
        (product (integerMatrix A.im) B a b m h l x y)) :=
  qt_trans (product_image A B a b m h l x y) (qt_symm (combine_congr a b
    (scalar_product A.re B a b m h l x y) (scalar_product A.im B a b m h l x y)))

private theorem flip_integer (B : QBody) (R : ZB) (a b : ZT n) (m h l x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product B (integerMatrix R) a b m h l y x)
      (product (integerMatrix (integerMatrix R).transpose.re) B.transpose a b m l h x y) := by
  refine qt_trans (product_flip B (integerMatrix R) a b m h l y x)
    (product_left _ _ _ _ _ _ _ _ _ _ _ _ (.allImpI (.andI (ZT.eq_refl _) ?_)))
  ipra_scope k sh Δ
  have t := ((integerMatrix R).transpose_at (Γ := Δ) k (sh l) (sh x)).andE₂
  simp only [integerMatrix,cell,val,ZB.val_zero] at t ⊢
  exact t

private theorem split_second (A B : QBody) (a b : ZT n) (m h l x y : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (product B A a b m h l y x)
      (combine a b (product B (integerMatrix A.re) a b m h l y x)
        (product B (integerMatrix A.im) a b m h l y x)) :=
  qt_trans (product_flip B A a b m h l y x)
    (qt_trans (split_first A.transpose B.transpose a b m l h x y)
      (qt_symm (combine_congr a b (flip_integer B A.re a b m h l x y)
        (flip_integer B A.im a b m h l x y))))

private theorem components (A : QBody) (m X Y x : PTm n)
    (ha : Γ ⊢[PRAAx] representsPair A m X Y x) :
    (Γ ⊢[PRAAx] representsScalar (integerMatrix A.re) m X x) ∧
    (Γ ⊢[PRAAx] representsScalar (integerMatrix A.im) m Y x) := by
  constructor <;> unfold representsScalar <;>
    ipra_enter [hh,hk] with [ha] using [subst_representsPair] <;>
    simp only [scalarCode,integerMatrix,cell,val,ZB.val_zero]
  · exact .andI (pair_at ha hh hk).andE₁ (ZT.eq_refl _)
  · exact .andI (pair_at ha hh hk).andE₂ (ZT.eq_refl _)

theorem commute_pair (A B : QBody) (a b : ZT n) (F G H K L m h l x y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hl : Γ ⊢[PRAAx] lt l m)
    (ha : Γ ⊢[PRAAx] representsPair A m (action F G m) (action F H m) x)
    (hb : Γ ⊢[PRAAx] representsPair B m (action F K m) (action F L m) y) :
    Γ ⊢[PRAAx] QT.eqFm (product A B a b m h l x y) (product B A a b m h l y x) := by
  obtain ⟨u,v⟩ := components A m _ _ x ha
  exact qt_trans (split_first A B a b m h l x y) (qt_trans (combine_congr a b
    (commute_at _ _ a b F G K L m h l x y hh hl u hb)
    (commute_at _ _ a b F H K L m h l x y hh hl v hb))
    (qt_symm (split_second A B a b m h l x y)))

#print axioms commute_pair

end LeanProofs.IPRA.Analysis.QuadraticMonicBlocks
