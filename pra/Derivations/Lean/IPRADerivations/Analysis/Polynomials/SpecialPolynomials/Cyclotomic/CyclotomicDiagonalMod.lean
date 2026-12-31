import IPRADerivations.Algebra.QuadraticAdjointSymmetry
import IPRADerivations.Algebra.QuadraticFrameCancellation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDiagonalFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameMod

/-! # Comparing diagonal frames at different input codes

The diagonal norm witnesses read the common precision, quadratic
parameter and offset. Their only remaining dependence on the input
is through the mask at the current column. The same mask determines
the column sign in the reverse frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm
  (constants linears constants_at linears_at choose)
open LeanProofs.IPRA.QBody (rectMod subst_rectMod congr_of_eq congr_trans congr_symm congr_scale
  qt_trans qt_symm qt_scale_eq pair_at maskedPair twoTerms signature signedColumns signed_columns_at
  rect_mod_at)
open private offset precision offset_at precision_at from
  IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDiagonalFrame
open private QBody.signature_read from IPRADerivations.Algebra.QuadraticSignedColumns

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameMask (f : PTm 2) (U x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift y))

ipra_subst sameMask [subst_inst2]

theorem same_mask_at {f : PTm 2} {U x y j : PTm n}
    (h : Γ ⊢[PRAAx] sameMask f U x y) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] inst2 f j x ≐ inst2 f j y := by
  ipra_elim h at j with [hj] using [sameMask,subst_inst2]

/-- A mask may depend on both the slot and the rank of the frame. -/
def rankMask (f size : PTm 2) : PTm 2 :=
  inst2 f (var 0) (inst2 size zero (var 1))

theorem rank_mask_at (f size : PTm 2) (j x : PTm n) :
    inst2 (rankMask f size) j x = inst2 f j (inst2 size zero x) := by
  change Syn.subst ![j,x] (rankMask f size) = _
  simp only [rankMask,subst_inst2,Syn.subst_var,PTm.subst_zero]
  rfl

theorem same_rank_mask (f size : PTm 2) (U x y : PTm n)
    (hx : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hy : Γ ⊢[PRAAx] inst2 size zero y ≐ U) :
    Γ ⊢[PRAAx] sameMask (rankMask f size) U x y := by
  unfold sameMask
  ipra_enter [_hi] with [hx,hy] using [rank_mask_at]
  exact congrInst2 f (.eqRefl _) (hx.eqTrans hy.eqSymm)

private theorem choose_eq {a b : PTm n} (v w : QT n) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] QT.eqFm (choose a v w) (choose b v w) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [choose,QT.add,scale,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,
      natEq (Common.congrEqb e (.eqRefl zero))]

private theorem signature_eq (f : PTm 2) (j x y : PTm n)
    (e : Γ ⊢[PRAAx] inst2 f j x ≐ inst2 f j y) :
    Γ ⊢[PRAAx] ZT.eq ((signature f).val j x) ((signature f).val j y) := by
  rw [QBody.signature_read,QBody.signature_read]
  have t := Common.congrEqb e (.eqRefl zero)
  exact congrAdd (congrMonus (.eqRefl one) t) t.eqSymm

private theorem masked_pair_eq (A B : QBody) (i j a h x y : PTm n)
    (e : Γ ⊢[PRAAx] QT.eqFm (A.val j x) (A.val j y))
    (d : Γ ⊢[PRAAx] QT.eqFm (B.val j x) (B.val j y)) :
    Γ ⊢[PRAAx] QT.eqFm (maskedPair A B i j a h x) (maskedPair A B i j a h y) := by
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [maskedPair,twoTerms,QT.add,scale,ZT.toZ_add,ZT.toZ_mul,
      ZT.toZ_eq e.andE₁,ZT.toZ_eq e.andE₂,ZT.toZ_eq d.andE₁,ZT.toZ_eq d.andE₂]

private theorem diagonal_pair_eq (f size : PTm 2) (T P U V a K x y p N i j h : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V (diagonalArgs T a K x)) ≐ N)
    (hv : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V (diagonalArgs T a K y)) ≐ N)
    (hf : Γ ⊢[PRAAx] sameMask f N (frameArgs P U V (diagonalArgs T a K x))
      (frameArgs P U V (diagonalArgs T a K y))) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := fun t => pairT p (frameArgs P U V (diagonalArgs T a K t))
    Γ ⊢[PRAAx] QT.eqFm ((diagonalFrame f size).cell (i*N+j) h (z x))
      ((diagonalFrame f size).cell (i*N+j) h (z y)) := by
  let w := fun t => frameArgs P U V (diagonalArgs T a K t)
  let A := constants f diagonalParameter precision
  let B := linears f diagonalParameter precision
  have c (t : PTm n) := constants_at f diagonalParameter precision T _ p j (w t)
    (diagonal_parameter (Γ := Γ) T P U V a K t p) (precision_at T P U V a K t p)
  have d (t : PTm n) := linears_at f diagonalParameter precision T _ p j (w t)
    (diagonal_parameter (Γ := Γ) T P U V a K t p) (precision_at T P U V a K t p)
  have e := same_mask_at hf hj
  refine qt_trans (pair_at A B size offset N a p (w x) i j h hu (offset_at T P U V a K x) hj)
    (qt_trans ?_ (qt_symm (pair_at A B size offset N a p (w y) i j h hv (offset_at T P U V a K y) hj)))
  exact masked_pair_eq A B i j a h _ _
    (qt_trans (c x) (qt_trans (choose_eq _ _ e) (qt_symm (c y))))
    (qt_trans (d x) (qt_trans (choose_eq _ _ e) (qt_symm (d y))))

theorem diagonal_frame_mod (f size : PTm 2) (T P U V a K x y p N k : PTm n)
    (hk : Γ ⊢[PRAAx] le one k)
    (hu : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V (diagonalArgs T a K x)) ≐ N)
    (hv : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V (diagonalArgs T a K y)) ≐ N)
    (hf : Γ ⊢[PRAAx] sameMask f N (frameArgs P U V (diagonalArgs T a K x))
      (frameArgs P U V (diagonalArgs T a K y))) :
    let z := fun t => pairT p (frameArgs P U V (diagonalArgs T a K t))
    Γ ⊢[PRAAx] rectMod (diagonalFrame f size) (diagonalFrame f size) k (N*N) (phi P) (z x) (z y) := by
  dsimp only [rectMod]
  ipra_enter [hs,_hh] with [hk,hu,hv,hf] using
    [subst_inst2,subst_sameMask,frameArgs,diagonalArgs,subst_pairT,phi]
  ipra_scope [s,h] sh Δ shifting [N,T,P,U,V,a,K,x,y,p]
  have d := ZB.rowMajor_index N' N' s hs
  refine congr_of_eq hk (qt_trans ((diagonalFrame f size).cell_congr _ d.andE₂.andE₂ (.eqRefl h))
    (qt_trans ?_ (qt_symm ((diagonalFrame f size).cell_congr _ d.andE₂.andE₂ (.eqRefl h)))))
  exact diagonal_pair_eq f size T' P' U' V' a' K' x' y' p' N' _ _ h hu hv hf d.andE₂.andE₁

theorem signed_rect_mod (f size : PTm 2) (A B : QBody) (U N x y p q K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 size zero y ≐ U)
    (hf : Γ ⊢[PRAAx] sameMask f U x y)
    (e : Γ ⊢[PRAAx] rectMod A B K (U*U) N (pairT p x) (pairT q y)) :
    Γ ⊢[PRAAx] rectMod (signedColumns (signature f) A size) (signedColumns (signature f) B size)
      K (U*U) N (pairT p x) (pairT q y) := by
  unfold rectMod
  ipra_enter [hs,hh] with [hk,hu,hv,hf,e] using
    [subst_inst2,subst_sameMask,subst_rectMod,subst_pairT]
  ipra_scope [s,h] sh Δ shifting [U,x,y,p,q]
  have d := ZB.rowMajor_index U' U' s hs
  have hj := d.andE₂.andE₁
  have t := signature_eq f _ x' y' (same_mask_at hf hj)
  have u := qt_trans ((signedColumns (signature f) A size).cell_congr (pairT p' x')
    d.andE₂.andE₂ (.eqRefl h)) (signed_columns_at _ _ _ _ _ _ _ _ _ hu hj)
  have v := qt_trans ((signedColumns (signature f) B size).cell_congr (pairT q' y')
    d.andE₂.andE₂ (.eqRefl h)) (signed_columns_at _ _ _ _ _ _ _ _ _ hv hj)
  have r := rect_mod_at _ _ _ _ _ _ _ _ _ e (Order.mul_add_lt_mul d.andE₁ hj) hh
  exact congr_trans (congr_of_eq hk (qt_trans u (qt_scale_eq _ t)))
    (congr_trans (congr_scale _ hk r) (congr_symm (congr_of_eq hk v)))

#print axioms subst_sameMask
#print axioms same_mask_at
#print axioms rank_mask_at
#print axioms same_rank_mask
#print axioms diagonal_frame_mod
#print axioms signed_rect_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
