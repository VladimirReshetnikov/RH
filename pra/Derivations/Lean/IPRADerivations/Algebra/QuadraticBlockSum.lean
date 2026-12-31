import IPRADerivations.Algebra.QuadraticMatrixFamily
import IPRADerivations.Foundations.SignedBlockSum

/-! # Summing a family supported on one block at a fixed entry

If entry (i,l) of the family is zero outside block u and has
integer values fₖ inside it, the linear combination at that
entry needs only the u-th slice of the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ scale subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted (g : ZB) (s u k z w : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (eqb s u) * g.val k (pairT z (pairT s w)))
      (ZT.ofNat (eqb s u) * g.val k (pairT z (pairT u w))) := by
  ipra_rcases eq_or_ne s u as hit | miss
  · apply ZT.derive
    simp only [ZT.toZ_mul,ZB.toZ_val_congr g (.eqRefl k)
      (congrPairT (.eqRefl z) (congrPairT hit (.eqRefl w)))]
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_of_ne miss)]
    simp

private theorem summand (X W : QBody) (f : ZB) (a b : ZT n)
    (R u i l j p x y z s k : PTm n)
    (h : Γ ⊢[PRAAx] QT.eqFm (X.cell i l (pairT p (pairT (s*R+k) x)))
      ⟨ZT.ofNat (eqb s u) * f.val k z,ZT.ofNat zero⟩) :
    let w := pairT u (sliceArgs R j y)
    let d := termArgs a b i j (pairT l (pairT p x)) y
    Γ ⊢[PRAAx] QT.eqFm ((terms (family X) W).val (s*R+k) d)
      (scale (ZT.ofNat (eqb s u))
        ⟨(ZB.dotBody f (slices W).re).val k (pairT z w),
         (ZB.dotBody f (slices W).im).val k (pairT z w)⟩) := by
  intro w d
  have r := terms_at (Γ := Γ) (family X) W a b i j (pairT l (pairT p x)) y (s*R+k)
  have t := family_at (Γ := Γ) X i l p x (s*R+k)
  have e := slices_at (Γ := Γ) W R j y s k
  have v (g : ZB) := ZB.dot_at (Γ := Γ) f g z (pairT s (sliceArgs R j y)) k
  have m (g : ZB) := weighted (Γ := Γ) (ZB.dotBody f g) s u k z (sliceArgs R j y)
  refine .andI (ZT.eq_trans r.andE₁ (ZT.eq_trans ?_ (m (slices W).re)))
    (ZT.eq_trans r.andE₂ (ZT.eq_trans ?_ (m (slices W).im))) <;> apply ZT.derive <;>
    simp only [QT.mul,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq t.andE₁,ZT.toZ_eq t.andE₂,
      ZT.toZ_eq h.andE₁,ZT.toZ_eq h.andE₂,ZT.toZ_eq (v _),ZT.toZ_ofNat] <;>
    simp only [cell,val] at e ⊢ <;>
    simp [ZT.toZ_eq e.andE₁,ZT.toZ_eq e.andE₂] <;> ring

theorem linear_block (X W : QBody) (f : ZB) (a b : ZT n)
    (L R u i l j p x y z : PTm n) (hu : Γ ⊢[PRAAx] lt u L)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
        QT.eqFm (X.cell (Syn.shift (Syn.shift i)) (Syn.shift (Syn.shift l))
          (pairT (Syn.shift (Syn.shift p))
            (pairT (var 1*Syn.shift (Syn.shift R)+var 0) (Syn.shift (Syn.shift x)))))
          ⟨ZT.ofNat (eqb (var 1) (Syn.shift (Syn.shift u))) *
            f.val (var 0) (Syn.shift (Syn.shift z)),ZT.ofNat zero⟩))) :
    let w := pairT u (sliceArgs R j y)
    Γ ⊢[PRAAx] QT.eqFm (linear X W a b (L*R) i l j p x y)
      ⟨ZB.dot f (slices W).re R z w,ZB.dot f (slices W).im R z w⟩ := by
  intro w
  let d := termArgs a b i j (pairT l (pairT p x)) y
  let D := terms (family X) W
  refine .andI
    (ZB.sum_block D.re (ZB.dotBody f (slices W).re) L R u d (pairT z w) hu (.allImpI (.allImpI ?_)))
    (ZB.sum_block D.im (ZB.dotBody f (slices W).im) L R u d (pairT z w) hu (.allImpI (.allImpI ?_)))
  · simp only [d,w,sliceArgs,termArgs,Syn.shift,subst_pairT,subst_args]
    exact (summand X W f (liftZ (liftZ a)) (liftZ (liftZ b)) _ _ _ _ _ _ _ _ _ _ _
      h.allImpOpen.allImpOpen).andE₁
  · simp only [d,w,sliceArgs,termArgs,Syn.shift,subst_pairT,subst_args]
    exact (summand X W f (liftZ (liftZ a)) (liftZ (liftZ b)) _ _ _ _ _ _ _ _ _ _ _
      h.allImpOpen.allImpOpen).andE₂

#print axioms linear_block

end LeanProofs.IPRA.QBody
