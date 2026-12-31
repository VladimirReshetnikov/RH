import IPRADerivations.Core.SumLemmas
import IPRADerivations.Foundations.SignedDotRemainder
import IPRADerivations.Foundations.SignedRowCongruence

/-! # Congruence of signed matrix actions

Each row uses N input entries and produces one of M output entries.
Reducing both factors of every dot product to natural digits allows
the matrix and vector programs and their parameters to vary independently. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameMod (f g : ZB) (N x y D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    remainder (f.val (var 0) (Syn.shift x)) (Syn.shift D) ≐
      remainder (g.val (var 0) (Syn.shift y)) (Syn.shift D))

def matrixMod (R S : ZB) (M N p q D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    sameMod R S (Syn.shift N) (pairT (var 0) (Syn.shift p))
      (pairT (var 0) (Syn.shift q)) (Syn.shift D))

ipra_subst sameMod [Syn.shift_subst,Syn.subst_shift,subst_remainder,subst_val]
ipra_subst matrixMod [Syn.shift_subst,Syn.subst_shift,subst_sameMod,subst_pairT]

theorem sameMod_at {f g : ZB} {N x y D j : PTm n}
    (h : Γ ⊢[PRAAx] sameMod f g N x y D) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] remainder (f.val j x) D ≐ remainder (g.val j y) D := by
  ipra_elim h at j with [hj] using [sameMod,subst_remainder,subst_val]

theorem matrixMod_at {R S : ZB} {M N p q D i : PTm n}
    (h : Γ ⊢[PRAAx] matrixMod R S M N p q D) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] sameMod R S N (pairT i p) (pairT i q) D := by
  ipra_elim h at i with [hi] using [matrixMod,subst_sameMod,subst_pairT]

theorem dot_mod {a b c d : ZB} {N x y u v D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] sameMod a c N x u D) (k : Γ ⊢[PRAAx] sameMod b d N y v D) :
    Γ ⊢[PRAAx] remainder (dot a b N x y) D ≐ remainder (dot c d N u v) D := by
  refine (dot_remainder a b N x y D hD).eqTrans
    ((congrAp2 remF ?_ (.eqRefl D)).eqTrans (dot_remainder c d N u v D hD).eqSymm)
  unfold digitDot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT]
  exact (digitBody_at a b _ _ _ _).eqTrans
    ((congrMul h.allImpOpen k.allImpOpen).eqTrans (digitBody_at c d _ _ _ _).eqSymm)

theorem action_mod (R S f g : ZB) (M N p q x y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] matrixMod R S M N p q D)
    (k : Γ ⊢[PRAAx] sameMod f g N x y D) :
    Γ ⊢[PRAAx] sameMod (action R f) (action S g) M (actionArgs N p x) (actionArgs N q y) D := by
  unfold sameMod
  ipra_enter [_hi] with [hD,k] using [subst_actionArgs,subst_sameMod]
  exact (remainder_congr hD (action_at R f _ _ _ _)).eqTrans
    ((dot_mod hD h.allImpOpen k).eqTrans (remainder_congr hD (action_at S g _ _ _ _)).eqSymm)

theorem action_matrix_mod (R S f : ZB) (M N p q x D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] matrixMod R S M N p q D) :
    Γ ⊢[PRAAx] sameMod (action R f) (action S f) M (actionArgs N p x) (actionArgs N q x) D :=
  action_mod R S f f M N p q x x D hD h (.allImpI (.eqRefl _))

theorem action_vector_mod (R f g : ZB) (M N p x y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (k : Γ ⊢[PRAAx] sameMod f g N x y D) :
    Γ ⊢[PRAAx] sameMod (action R f) (action R g) M (actionArgs N p x) (actionArgs N p y) D :=
  action_mod R R f g M N p p x y D hD (.allImpI (.allImpI (.eqRefl _))) k

theorem action_mod_closed (R S f g : ZB) :
    let M : PTm 7 := var 0
    let N : PTm 7 := var 1
    let p : PTm 7 := var 2
    let q : PTm 7 := var 3
    let x : PTm 7 := var 4
    let y : PTm 7 := var 5
    let D : PTm 7 := succ (var 6)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (matrixMod R S M N p q D ⋏ sameMod f g N x y D ⟶
        sameMod (action R f) (action S g) M (actionArgs N p x) (actionArgs N q y) D) :=
  closeUniv 7 (.impI (action_mod R S f g _ _ _ _ _ _ _ (Common.one_le_succ _)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms sameMod_at
#print axioms matrixMod_at
#print axioms dot_mod
#print axioms action_mod
#print axioms action_matrix_mod
#print axioms action_vector_mod
#print axioms action_mod_closed

/-! ## Nonnegative representatives -/

open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (reduced_natural remainder_range)

def digitVector (f : ZB) : ZB :=
  bundle (k := 1) (ZT.ofNat (remainder (f.val (var 0) (var 2)) (var 1)))

def digitMatrix (R : ZB) : ZB :=
  bundle (k := 2) (ZT.ofNat (remainder (R.val (var 0) (pairT (var 1) (var 3))) (var 2)))

theorem digit_vector_at (f : ZB) (x D j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((digitVector f).val j (pairT D x))
      (ZT.ofNat (remainder (f.val j x) D)) := by
  have e := bundle_at (Γ := Γ) (k := 1)
    (ZT.ofNat (remainder (f.val (var 0) (var 2)) (var 1))) j ![D,x]
  simp only [ZT.subst_ofNat,subst_remainder,subst_val] at e
  exact e

theorem digit_matrix_at (R : ZB) (p D i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((digitMatrix R).val j (pairT i (pairT D p)))
      (ZT.ofNat (remainder (R.val j (pairT i p)) D)) := by
  have e := bundle_at (Γ := Γ) (k := 2)
    (ZT.ofNat (remainder (R.val (var 0) (pairT (var 1) (var 3))) (var 2))) j ![i,D,p]
  simp only [ZT.subst_ofNat,subst_remainder,subst_val,subst_pairT] at e
  exact e

private theorem digit_congr {u v : ZT n} {D : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] ZT.eq v (ZT.ofNat (remainder u D))) :
    Γ ⊢[PRAAx] remainder u D ≐ remainder v D :=
  ((remainder_congr hd h).eqTrans (reduced_natural D _ hd (remainder_range u D hd))).eqSymm

theorem digit_vector (f : ZB) (L x D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sameMod f (digitVector f) L x (pairT D x) D := by
  unfold sameMod
  ipra_enter [_hj] with [hd] using [subst_pairT]
  exact digit_congr hd (digit_vector_at f _ _ _)

theorem digit_matrix (R : ZB) (N L p D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] matrixMod R (digitMatrix R) N L p (pairT D p) D := by
  unfold matrixMod sameMod
  ipra_enter [_hi,_hj] with [hd] using [subst_pairT]
  exact digit_congr hd (digit_matrix_at R _ _ _ _)

#print axioms digit_vector_at
#print axioms digit_matrix_at
#print axioms digit_vector
#print axioms digit_matrix

end LeanProofs.IPRA.ZB
