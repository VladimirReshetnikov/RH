import IPRADerivations.Algebra.QuadraticProductScale
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFullFrame

/-! # Entries of the cyclotomic frame operator

On the input Z^k in position (r,s) the output in position (i,j) is
Aᵢᵣ Z^k Bₛⱼ. Its coefficient of Z^h is entry (h,k) of the product
of the two regular representation blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm tile tileArgs tile_at product product_right product_diagonal_right
   diagonal diagonalArgs diagonal_at selector recover_column sum_scale termArgs terms_at
   block_unit_at mul_at mulArgs frame_columns_at)
open private QBody.masked QBody.select_term from IPRADerivations.Algebra.QuadraticDiagonalBlocks
open CyclotomicPowerMatrix (powerMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem input_row (P U V x p r s k u l t : PTm n)
    (hs : Γ ⊢[PRAAx] lt s V) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (hl : Γ ⊢[PRAAx] lt l (phi P)) (ht : Γ ⊢[PRAAx] lt t (V*phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      (basisInput.cell (u*phi P+l) t (pairT p (pairT ((r*V+s)*phi P+k) (frameArgs P U V x))))
      (scale (ZT.ofNat (eqb u r)) ((diagonal powerMatrix).cell (s*phi P+l) t
        (diagonalArgs (phi P) (pairT k P)))) := by
  have d := ZB.rowMajor_index V (phi P) t ht
  let v := quo t (phi P)
  let w := rem t (phi P)
  have a := block_unit_at powerMatrix V (phi P) P p r s k u l v w hs hk hl d.andE₂.andE₁
  have b := diagonal_at powerMatrix (phi P) (pairT k P) s l v w hl d.andE₂.andE₁
  have e := qt_symm (qt_trans ((diagonal powerMatrix).cell_congr _ (.eqRefl _) d.andE₂.andE₂) b)
  refine qt_trans (basisInput.cell_congr _ (.eqRefl _) d.andE₂.andE₂)
    (qt_trans (input_read P U V x p _ _ _)
      (qt_trans a (qt_trans ?_ (QBody.masked (.impI e.wk)))))
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [scale,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,natEq (eqb_comm v s),_root_.mul_assoc]

private theorem input_source (B : QBody) (a b : ZT n) (P U V x p r s k u l j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s V) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (hl : Γ ⊢[PRAAx] lt l (phi P)) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] QT.eqFm
      (product basisInput (source B) a b (V*phi P) (u*phi P+l) j
        (pairT p (pairT ((r*V+s)*phi P+k) (frameArgs P U V x))) (pairT p (frameArgs P U V x)))
      ((diagonal (tile (target B))).cell (u*phi P+l) (r*phi P+k)
        (diagonalArgs (phi P) (tileArgs (phi P) s j (pairT p (frameArgs P V U x))))) := by
  have c : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi P)) ⟶
      QT.eqFm (powerMatrix.cell (var 0) (Syn.shift zero) (Syn.shift (pairT k P)))
        (selector (ZT.ofNat one) (Syn.shift k) (var 0))) := by
    ipra_enter [ht] with [hp,hk] using [phi,subst_pairT]
    exact first_column _ _ _ hp hk ht
  have e := recover_column powerMatrix (target B) a b V V (phi P) (pairT k P)
    (pairT p (frameArgs P V U x)) (s*phi P+l) j k (Order.mul_add_lt_mul hs hl) hj hk
    (target_respects B a b P V U k x p hp hk) c
  refine qt_trans ?_ (qt_symm (diagonal_at (tile (target B)) (phi P) _ u l r k hl hk))
  refine qt_trans ?_ (QBody.masked (.impI (qt_trans e.wk (qt_symm (tile_at (target B) (phi P) s j _ l k)))))
  refine sum_scale (QBody.terms basisInput (source B)) (QBody.terms (diagonal powerMatrix) (target B))
    (ZT.ofNat (eqb u r)) (V*phi P) _ _ ?_
  ipra_enter [ht] with [hp,hs,hk,hl] using [termArgs,subst_args,diagonalArgs,frameArgs,
    phi,subst_pairT,liftZ,ZT.subst_ofNat,subst_eqb]
  ipra_scope t sh Δ
  have r₁ := input_row (sh P) (sh U) (sh V) (sh x) (sh p) (sh r) (sh s) (sh k)
    (sh u) (sh l) t hs hk hl ht
  refine qt_trans (terms_at basisInput (source B) (liftZ a) (liftZ b) _ _ _ _ t)
    (QBody.select_term _ _ _ _ _ _ _ _ _ r₁ (.impI ?_)
      (terms_at (diagonal powerMatrix) (target B) (liftZ a) (liftZ b) _ _ _ _ t))
  exact (source_full B (sh P) (sh U) (sh V) (sh x) (sh p) t (sh j) hp ht).wk

theorem operator_entry (A B : QBody) (T P U V x p i j h r s k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j V) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hr : Γ ⊢[PRAAx] lt r U) (hs : Γ ⊢[PRAAx] lt s V) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm
      ((operator A B).cell ((i*V+j)*phi P+h) ((r*V+s)*phi P+k) (pairT p (operatorArgs T P U V x)))
      (product (tile (target A)) (tile (target B)) (-ZT.ofNat T) (ZT.ofNat one) (phi P) h k
        (tileArgs (phi P) i r (pairT p (frameArgs P U V x)))
        (tileArgs (phi P) s j (pairT p (frameArgs P V U x)))) := by
  let m := phi P
  let z := pairT p (frameArgs P U V x)
  let w := tileArgs m s j (pairT p (frameArgs P V U x))
  refine qt_trans (frame_columns_at (target A) basisInput (source B) T U V m
    (frameArgs P U V x) p i j h _ hj hh)
    (qt_trans ?_ (product_diagonal_right (target A) (tile (target B)) (tile (target A))
      (-ZT.ofNat T) (ZT.ofNat one) U m (i*m+h) h r k z w (tileArgs m i r z) hr hk ?_))
  · refine product_right (target A) (basisInput.mul (source B)) (diagonal (tile (target B)))
      (-ZT.ofNat T) (ZT.ofNat one) (U*m) (i*m+h) j (r*m+k) z _ _ ?_
    ipra_enter [ht] with [hp,hj,hs,hk] using [m,z,w,tileArgs,diagonalArgs,mulArgs,frameArgs,
      subst_args,ZT.subst_neg,ZT.subst_ofNat,phi,subst_pairT]
    ipra_scope t sh Δ
    have d := ZB.rowMajor_index (sh U) (phi (sh P)) t ht
    refine qt_trans ((basisInput.mul (source B)).cell_congr _ d.andE₂.andE₂ (.eqRefl _))
      (qt_trans (mul_at basisInput (source B) (-ZT.ofNat (sh T)) (ZT.ofNat one) _ _ _ _ _)
        (qt_trans ?_ (qt_symm ((diagonal (tile (target B))).cell_congr _ d.andE₂.andE₂ (.eqRefl _)))))
    exact input_source B (-ZT.ofNat (sh T)) (ZT.ofNat one) (sh P) (sh U) (sh V) (sh x)
      (sh p) (sh r) (sh s) (sh k) _ _ (sh j) hp hs hk d.andE₂.andE₁ hj
  · refine .allImpI ?_
    simp only [tileArgs,Syn.shift,subst_pairT,PTm.subst_add,PTm.subst_mul]
    exact qt_symm (tile_at _ _ _ _ _ _ _)

#print axioms operator_entry

end LeanProofs.IPRA.Analysis.CyclotomicFrame
