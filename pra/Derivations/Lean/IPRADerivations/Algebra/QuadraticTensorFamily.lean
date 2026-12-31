import IPRADerivations.Algebra.QuadraticTensorNorm

/-! # Prescribed norms for a family of quadratic pairs

Each coordinate has a prescribed signed norm. Both coefficient programs
read a local parameter p in addition to the external parameter x.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Algebra.QuadraticTensorNorm

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] theorem subst_normValue {m : ℕ} (s : Fin n → PTm m)
    (T K : PTm n) (A B : QT n) (e : ZT n) :
    (normValue T K A B e).subst s = normValue (Syn.subst s T) (Syn.subst s K)
      ⟨A.re.subst s,A.im.subst s⟩ ⟨B.re.subst s,B.im.subst s⟩ (e.subst s) := by
  simp only [normValue,QBody.congr,constantTerm,linearTerm,QT.add,QT.sub,QT.mul,QT.conj,
    QT.zero,QT.ofInt,Fm.subst_and,Fm.subst_eq,subst_remainder,ZT.subst_ofNat,ZT.subst_natLit,
    ZT.subst_add,ZT.subst_sub,ZT.subst_mul,ZT.subst_neg,one,PTm.subst_succ,PTm.subst_zero]

def familyNorm (σ : ZB) (A B : QBody) (T K U p x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    normValue (Syn.shift T) (Syn.shift K)
      (A.val (var 0) (pairT (Syn.shift p) (Syn.shift x)))
      (B.val (var 0) (pairT (Syn.shift p) (Syn.shift x)))
      (σ.val (var 0) (Syn.shift x)))

@[simp] theorem subst_familyNorm {m : ℕ} (s : Fin n → PTm m)
    (σ : ZB) (A B : QBody) (T K U p x : PTm n) :
    (familyNorm σ A B T K U p x).subst s = familyNorm σ A B (Syn.subst s T)
      (Syn.subst s K) (Syn.subst s U) (Syn.subst s p) (Syn.subst s x) := by
  simp [familyNorm,QBody.val,subst_normValue,ZB.subst_val,subst_pairT,Syn.subst_up_shift]

theorem family_at {σ : ZB} {A B : QBody} {T K U p x j : PTm n}
    (h : Γ ⊢[PRAAx] familyNorm σ A B T K U p x) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] normValue T K (A.val j (pairT p x)) (B.val j (pairT p x)) (σ.val j x) := by
  unfold familyNorm at h
  simp only [QBody.val]
  ipra_elim h at j with [hj] using [subst_normValue,QBody.val,ZB.subst_val,subst_pairT]

#print axioms subst_normValue
#print axioms subst_familyNorm
#print axioms family_at

end LeanProofs.IPRA.Algebra.QuadraticTensorNorm
