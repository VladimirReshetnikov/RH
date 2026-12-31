import IPRADerivations.Algebra.QuadraticProductCongruence

/-! # Conjugate transpose over a quadratic order

The scalar conjugation sends the generator ω to b − ω. Applying
the conjugate transpose twice recovers the original array. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def conjArgs (b : ZT n) (x : PTm n) := pairT b.pos (pairT b.neg x)

def conjugateTranspose (A : QBody) := bundle (k := 3)
  (QT.conj ⟨var 2,var 3⟩ (A.cell (var 0) (var 1) (var 4)))

theorem conjugate_transpose_at (A : QBody) (b : ZT n) (i j x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((conjugateTranspose A).cell j i (conjArgs b x)) (QT.conj b (A.cell i j x)) := by
  have e := bundle_at (Γ := Γ) (k := 3) (QT.conj ⟨var 2,var 3⟩ (A.cell (var 0) (var 1) (var 4)))
    i ![j,b.pos,b.neg,x]
  simp only [QT.conj,ZT.subst_add,ZT.subst_mul,ZT.subst_neg,cell,val,ZB.subst_val,subst_pairT] at e
  exact e

theorem conjugate_transpose_twice (A : QBody) (b : ZT n) (i j x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      ((conjugateTranspose (conjugateTranspose A)).cell i j (conjArgs b (conjArgs b x)))
      (A.cell i j x) := by
  refine qt_trans (conjugate_transpose_at _ _ _ _ _) ?_
  have h := conjugate_transpose_at (Γ := Γ) A b i j x
  apply QT.derive (ZT.ofNat zero) b
  rw [QT.toQ_conj,QT.toQ_eq _ _ h,QT.toQ_conj,star_star]

#print axioms conjugate_transpose_at
#print axioms conjugate_transpose_twice

end LeanProofs.IPRA.QBody
