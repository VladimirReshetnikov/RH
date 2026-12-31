import IPRADerivations.Algebra.IntegerLinearTerm
import IPRADerivations.Algebra.QuadraticIntertwiningEquality
import IPRADerivations.Algebra.QuadraticRectangleMod

/-! # Exact recovery of bounded quadratic entries from residues

If each coordinate has magnitude at most b, two such coordinates
differ by at most 2b. A multiple of 2b + 1 in this range vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_tri zabs_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace DiophantineNumberTheory.SignedEuclidean

theorem equal_of_short_residues {u v : ZT n} {b m : PTm n}
    (s : Γ ⊢[PRAAx] le (zabs u) b) (t : Γ ⊢[PRAAx] le (zabs v) b)
    (hm : Γ ⊢[PRAAx] lt (b+b) m) (h : Γ ⊢[PRAAx] remainder u m ≐ remainder v m) :
    Γ ⊢[PRAAx] ZT.eq u v := by
  have tri : Γ ⊢[PRAAx] le (zabs (u-v)) (zabs u+zabs (-v)) :=
    zabs_tri (by rw [ZT.toZ_sub,ZT.toZ_neg,sub_eq_add_neg])
  have size := le_trans tri (Common.add_le_add s (le_congr (zabs_neg v).eqSymm (.eqRefl b) t))
  have d := same_remainder_difference u v m (le_trans (Common.one_le_succ _) hm) h
  have z := Algebra.IntegerLinearTerm.small_multiple d (le_trans (Order.succ_le_succ size) hm)
  ipra_lc ZT.toZ_eq z

#print axioms equal_of_short_residues

end DiophantineNumberTheory.SignedEuclidean

namespace QBody

open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (equal_of_short_residues)

def rectSmall (A : QBody) (b M N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      let u := A.cell (var 1) (var 0) (Syn.shift (Syn.shift x))
      le (zabs u.re) (Syn.shift (Syn.shift b)) ⋏ le (zabs u.im) (Syn.shift (Syn.shift b))))

ipra_subst rectSmall [subst_zabs,cell,val,ZB.subst_val,subst_pairT]

theorem rect_small_at (A : QBody) (b M N x i j : PTm n)
    (s : Γ ⊢[PRAAx] rectSmall A b M N x)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] le (zabs (A.cell i j x).re) b ⋏ le (zabs (A.cell i j x).im) b := by
  ipra_elim s at i with [hi] using [rectSmall,subst_zabs,cell,val,ZB.subst_val,
      subst_pairT,Syn.subst_up_shift]
    at j with [hj] using [subst_zabs,cell,val,ZB.subst_val,subst_pairT]

theorem rect_mod_of_agrees (A B : QBody) (K M N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] agrees A B M N x y) :
    Γ ⊢[PRAAx] rectMod A B K M N x y := by
  unfold rectMod
  ipra_enter [hi,hj] with [hk,h] using [subst_agrees]
  exact congr_of_eq hk (agrees_at A B _ _ _ _ _ _ h hi hj)

theorem rect_equal_of_mod (A B : QBody) (b M N x y : PTm n)
    (s : Γ ⊢[PRAAx] rectSmall A b M N x) (t : Γ ⊢[PRAAx] rectSmall B b M N y)
    (h : Γ ⊢[PRAAx] rectMod A B (succ (b+b)) M N x y) :
    Γ ⊢[PRAAx] agrees A B M N x y := by
  unfold agrees agreesRow
  ipra_enter [hi,hj] with [s,t,h] using [subst_rectSmall,subst_rectMod]
  have u := rect_small_at A _ _ _ _ _ _ s hi hj
  have v := rect_small_at B _ _ _ _ _ _ t hi hj
  have d := rect_mod_at A B _ _ _ _ _ _ _ h hi hj
  exact .andI (equal_of_short_residues u.andE₁ v.andE₁ (le_refl _) d.andE₁)
    (equal_of_short_residues u.andE₂ v.andE₂ (le_refl _) d.andE₂)

#print axioms subst_rectSmall
#print axioms rect_small_at
#print axioms rect_mod_of_agrees
#print axioms rect_equal_of_mod

end QBody

end LeanProofs.IPRA
