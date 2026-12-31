import ConciseIPRA.Interpretation
import IPRADerivations.Foundations.BlockCoordinates
import IPRADerivations.Foundations.FilteredRepresentativeIndex

/-! # Pairing bounded keys on the same retained rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def keyArgs (a b D : PTm n) := pairT a (pairT b D)

ipra_subst keyArgs

def pairKey (F G : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  inst2 F (var 0) (fstT (var 1)) * sndT z + inst2 G (var 0) (fstT z)

theorem pair_key_at (F G : PTm 2) (D a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairKey F G) i (keyArgs a b D) ≐ inst2 F i a * D + inst2 G i b := by
  ipra_eval! [pairKey,keyArgs,subst_inst2]

theorem paired_bound (K F G : PTm 2) (N C D x a b : PTm n)
    (hF : Γ ⊢[PRAAx] boundedVia K F N C x a) (hG : Γ ⊢[PRAAx] boundedVia K G N D x b) :
    Γ ⊢[PRAAx] boundedVia K (pairKey F G) N (C*D) x (keyArgs a b D) := by
  unfold boundedVia
  ipra_enter [hi,ai] with [hF,hG] using [subst_boundedVia,subst_keyArgs,subst_inst2]
  exact lt_congr (pair_key_at F G _ _ _ _).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (key_lt_via hF hi ai) (key_lt_via hG hi ai))

theorem paired_iff (F G : PTm 2) (D a b i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt (inst2 G i b) D) (hj : Γ ⊢[PRAAx] lt (inst2 G j b) D) :
    Γ ⊢[PRAAx] Fm.iff (inst2 (pairKey F G) i (keyArgs a b D) ≐ inst2 (pairKey F G) j (keyArgs a b D))
      (inst2 F i a ≐ inst2 F j a ⋏ inst2 G i b ≐ inst2 G j b) := by
  ipra_rw [pair_key_at F G D a b i,pair_key_at F G D a b j] using [subst_inst2,subst_keyArgs]
  exact .iffI (.impI (BlockCoordinates.unpack_label hi.wk hj.wk .hyp0))
    (.impI (congrAdd (congrMul Prf.hyp0.andE₁ (.eqRefl _)) Prf.hyp0.andE₂))

theorem paired_index_iff (K F G : PTm 2) (N D x a b i j : PTm n)
    (hG : Γ ⊢[PRAAx] boundedVia K G N D x b)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 K i x ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 K j x ≐ zero)) :
    Γ ⊢[PRAAx] Fm.iff (repIndex K (pairKey F G) N x (keyArgs a b D) i ≐
      repIndex K (pairKey F G) N x (keyArgs a b D) j)
      (repIndex K F N x a i ≐ repIndex K F N x a j ⋏ inst2 G i b ≐ inst2 G j b) := by
  refine (rep_index_iff K (pairKey F G) N x _ i j hi ai hj aj).iffTrans ?_
  exact (paired_iff F G D a b i j (key_lt_via hG hi ai) (key_lt_via hG hj aj)).iffTrans
    (.iffAnd (rep_index_iff K F N x a i j hi ai hj aj).iffSymm (.iffRefl _))

theorem paired_count (K F G : PTm 2) (N C D x a b : PTm n)
    (hF : Γ ⊢[PRAAx] boundedVia K F N C x a) (hG : Γ ⊢[PRAAx] boundedVia K G N D x b) :
    Γ ⊢[PRAAx] le (repCount K (pairKey F G) N x (keyArgs a b D)) (C*D) :=
  representative_count K _ N _ x _ (paired_bound K F G N C D x a b hF hG)

#print axioms subst_keyArgs
#print axioms pair_key_at
#print axioms paired_bound
#print axioms paired_iff
#print axioms paired_index_iff
#print axioms paired_count

end LeanProofs.IPRA.Foundations.FilteredEnumeration
