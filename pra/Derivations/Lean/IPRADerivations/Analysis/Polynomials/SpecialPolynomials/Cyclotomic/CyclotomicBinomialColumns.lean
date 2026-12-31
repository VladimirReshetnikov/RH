import IPRADerivations.Algebra.QuadraticBinomialDiagonal
import IPRADerivations.Algebra.QuadraticTensorColumns
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFullFrame

/-! # Multiplication columns of a two-term diagonal

The source column of a diagonal entry A + B Z^d has just two
addresses. Multiplication by Z^l turns those coefficients into
the two reduced powers at l and l+d. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftQ liftZ)
open LeanProofs.IPRA.Algebra.QuadraticTensorNorm (column)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (cell val pairDiagonal pair_at qt_symm qt_trans flatten_two twoTerms
    diagonal diagonalArgs diagonal_at product_column_two recover_column)
open CyclotomicPowerMatrix (powerMatrix power_matrix_at coefficient subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_pair (A B : QBody) (size offset : PTm 2) (P U V d p x s j : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (he : Γ ⊢[PRAAx] inst2 offset zero x ≐ d)
    (hd : Γ ⊢[PRAAx] lt d (phi P)) (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((source (pairDiagonal A B size offset)).cell s j
      (pairT p (frameArgs P V U x)))
      (twoTerms (A.val j (pairT p x)) (B.val j (pairT p x)) (j*phi P+zero) (j*phi P+d) s) := by
  have r := ZB.rowMajor_index U (phi P) s hs
  have h := r.andE₂.andE₁
  refine qt_trans ((source _).cell_congr _ r.andE₂.andE₂ (.eqRefl j))
    (qt_trans ?_ (qt_symm (QBody.two_terms_index _ _ _ _ r.andE₂.andE₂)))
  exact qt_trans (source_at _ P V U x p _ j _ h)
    (qt_trans (pair_at A B size offset U d p x _ _ _ hu he hj)
      (flatten_two _ _ _ _ _ _ _ h hd))

private theorem column_eval (a b s u v : ZT n) (A B X Y : QT n)
    (hx : Γ ⊢[PRAAx] QT.eqFm X (scale s ⟨u,ZT.ofNat zero⟩))
    (hy : Γ ⊢[PRAAx] QT.eqFm Y (scale s ⟨v,ZT.ofNat zero⟩)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.add (QT.mul a b X A) (QT.mul a b Y B)) (column A B s u v) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [column,QT.mul,scale,QT.add,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq hx.andE₁,
      ZT.toZ_eq hx.andE₂,ZT.toZ_eq hy.andE₁,ZT.toZ_eq hy.andE₂] <;>
    simp [ZT.toZ_ofNat] <;> ring

theorem diagonal_power (P l i h j k : PTm n)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((diagonal powerMatrix).cell (i*phi P+h) (j*phi P+k)
      (diagonalArgs (phi P) (pairT l P)))
      (scale (ZT.ofNat (eqb i j)) ⟨coefficient P h (l+k),ZT.ofNat zero⟩) := by
  have d := power_matrix_at (Γ := Γ) P l h k
  refine qt_trans (diagonal_at _ _ _ _ _ _ _ hh hk) (.andI ?_ ?_)
  · ipra_zlc [scale] ZT.toZ Γ (ZT.ofNat (eqb i j)) * d.andE₁
  · ipra_zlc [scale] ZT.toZ Γ (ZT.ofNat (eqb i j)) * d.andE₂

theorem target_pair (A B : QBody) (size offset : PTm 2) (P U V d p x i h j l : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (he : Γ ⊢[PRAAx] inst2 offset zero x ≐ d)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] lt d (phi P))
    (hi : Γ ⊢[PRAAx] lt i U) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hj : Γ ⊢[PRAAx] lt j U) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((target (pairDiagonal A B size offset)).cell (i*phi P+h) (j*phi P+l)
      (pairT p (frameArgs P U V x)))
      (column (A.val j (pairT p x)) (B.val j (pairT p x)) (ZT.ofNat (eqb i j))
        (coefficient P h l) (coefficient P h (l+d))) := by
  let X := pairDiagonal A B size offset
  let m := phi P
  let z := pairT p (frameArgs P U V x)
  let a : ZT n := ZT.ofNat zero
  let b : ZT n := ZT.ofNat one
  have h0 : Γ ⊢[PRAAx] lt zero m := le_trans (Common.one_le_succ _) hd
  have r := recover_column powerMatrix (target X) a b U U m (pairT l P) z (i*m+h) j l
    (Order.mul_add_lt_mul hi hh) hj hl (target_respects X a b P U V l x p hp hl) (by
      ipra_enter [ht] with [hp,hl] using [m,phi,subst_pairT]
      exact first_column _ _ _ hp hl ht)
  refine qt_trans (qt_symm r) (qt_trans (product_column_two _ _ a b (A.val j (pairT p x))
    (B.val j (pairT p x)) _ _ _ _ _ _ _ (Order.mul_add_lt_mul hj h0) (Order.mul_add_lt_mul hj hd) ?_)
    (column_eval a b _ _ _ _ _ _ _ ?_ (diagonal_power P l i h j d hh hd)))
  · ipra_enter [hs] with [hu,he,hp,hd,hj] using [m,z,liftQ,liftZ,val,ZB.subst_val,
      frameArgs,phi,subst_pairT,subst_inst2]
    ipra_scope s sh Δ
    exact qt_trans (qt_symm (source_full _ (sh P) (sh V) (sh U) _ _ _ _ hp hs))
      (source_pair A B size offset _ _ _ _ _ _ _ _ hu he hd hs hj)
  · have g := diagonal_power (Γ := Γ) P l i h j zero hh h0
    have e : Γ ⊢[PRAAx] ZT.eq (coefficient P h (l+zero)) (coefficient P h l) := by
      ipra_rw [add_zero l] using [ZT.subst_eq,subst_coefficient]
      exact ZT.eq_refl _
    exact .andI (by ipra_zlc [scale] g.andE₁ + ZT.toZ Γ (ZT.ofNat (eqb i j)) * e) g.andE₂

#print axioms source_pair
#print axioms diagonal_power
#print axioms target_pair

end LeanProofs.IPRA.Analysis.CyclotomicFrame
