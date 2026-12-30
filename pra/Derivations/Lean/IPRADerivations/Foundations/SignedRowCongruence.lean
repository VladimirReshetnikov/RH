import IPRADerivations.Foundations.SignedRowDivisibility
import IPRADerivations.Foundations.SignedDotLinearity
import IPRADerivations.Foundations.SignedSymmetricAction
import IPRADerivations.Core.SignedLinearCombination
import IPRADerivations.Core.IntegerEquality

/-! # Equality on a finite interval of signed entries

Pointwise agreement passes through matrix multiplication and
preserves divisibility of all entries by a positive modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem remainder_congr {a b : ZT n} {P : PTm n} (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] remainder a P ≐ remainder b P := by
  refine same_residue P a b (ZT.ofNat zero) hp ?_
  ipra_zlc h

#print axioms remainder_congr

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_congr remainder_of_divmod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Agreement of signed values on a finite interval, allowing separate parameters. -/
def sameOn (f g : ZB) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift y)))

ipra_subst sameOn [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,subst_val]

theorem sameOn_at {f g : ZB} {N x y i : PTm n}
    (h : Γ ⊢[PRAAx] sameOn f g N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq (f.val i x) (g.val i y) := by
  unfold sameOn at h
  ipra_elim h at i with [hi] using [ZT.subst_eq,subst_val]

theorem sameOn_symm {f g : ZB} {N x y : PTm n}
    (h : Γ ⊢[PRAAx] sameOn f g N x y) :
    Γ ⊢[PRAAx] sameOn g f N y x :=
  .allImpI (ZT.eq_symm h.allImpOpen)

theorem sameOn_trans {f g k : ZB} {N x y z : PTm n}
    (h : Γ ⊢[PRAAx] sameOn f g N x y) (e : Γ ⊢[PRAAx] sameOn g k N y z) :
    Γ ⊢[PRAAx] sameOn f k N x z :=
  .allImpI (ZT.eq_trans h.allImpOpen e.allImpOpen)

theorem dot_sameOn {a b c d : ZB} {N x y u v : PTm n}
    (h : Γ ⊢[PRAAx] sameOn a c N x u) (k : Γ ⊢[PRAAx] sameOn b d N y v) :
    Γ ⊢[PRAAx] ZT.eq (dot a b N x y) (dot c d N u v) := by
  refine dot_congr a b c d N x y u v (.allImpI ?_)
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq h.allImpOpen,ZT.toZ_eq k.allImpOpen]

theorem action_congr (R f g : ZB) (N p x y : PTm n)
    (h : Γ ⊢[PRAAx] sameOn f g N x y) :
    Γ ⊢[PRAAx] sameOn (action R f) (action R g) N (actionArgs N p x) (actionArgs N p y) := by
  unfold sameOn
  ipra_enter [_hi] with [h] using [subst_sameOn,subst_actionArgs]
  apply ZT.derive
  rw [ZT.toZ_eq (action_at R f _ _ _ _),ZT.toZ_eq (action_at R g _ _ _ _)]
  apply ZT.toZ_eq
  exact dot_sameOn (.allImpI (ZT.eq_refl _)) h

theorem testDiv_congr (f g : ZB) (N x y P : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] sameOn f g N x y)
    (h : Γ ⊢[PRAAx] le one (testDiv f N x P)) :
    Γ ⊢[PRAAx] le one (testDiv g N y P) := by
  refine testDiv_of_all g N y P ?_
  ipra_enter [hi] with [h,hp] using [subst_testDiv]
  exact (remainder_congr hp e.allImpOpen).eqSymm.eqTrans (divides_at f _ _ _ _ h hi)

theorem testDiv_of_multiple {f g : ZB} {N x y P : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] multiple f g N x y (ZT.ofNat P)) :
    Γ ⊢[PRAAx] le one (testDiv f N x P) := by
  refine testDiv_of_all f N x P ?_
  ipra_enter [_hi] with [hp]
  refine remainder_of_divmod _ zero _ (g.val (var 0) (Syn.shift y)) hp ?_ hp
  have hm := h.allImpOpen
  simp only [ZT.subst_ofNat,Syn.shift] at hm ⊢
  ipra_zlc hm

#print axioms testDiv_of_multiple

#print axioms subst_sameOn
#print axioms sameOn_at
#print axioms sameOn_symm
#print axioms sameOn_trans
#print axioms dot_sameOn
#print axioms action_congr
#print axioms testDiv_congr

end LeanProofs.IPRA.ZB
