import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeProduct
import IPRADerivations.Foundations.FiniteKeyLookup

/-! # Find the inverse without storing a second matrix

Look up the pair of products (AB, BA) at the key (I, I).
Any bounded two-sided inverse makes the search succeed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d a b v i j : PTm n}

open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup)

theorem identity_mul (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] lt a (size q d)) :
    Γ ⊢[PRAAx] mul q d (identity q d) a ≐ a := by
  have pos := le_trans Common.one_le_two hq
  refine ext hq (mul_lt _ _ _ pos) ha ?_
  unfold agrees
  ipra_enter [_hv] with [hq,pos] using [subst_mul,subst_identity,subst_act,pw]
  exact (mul_act _ _ _ _ pos).eqTrans (identity_act hq (act_lt _ _ _ pos))

theorem mul_identity (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] lt a (size q d)) :
    Γ ⊢[PRAAx] mul q d a (identity q d) ≐ a := by
  have pos := le_trans Common.one_le_two hq
  refine ext hq (mul_lt _ _ _ pos) ha ?_
  unfold agrees
  ipra_enter [hv] with [hq,pos] using [subst_mul,subst_identity,subst_act,pw]
  exact (mul_act _ _ _ _ pos).eqTrans (act_congr _ _ _ (identity_act hq hv))

def key : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let a := sndT (sndT (var 1))
  pairT (mul q d a (var 0)) (mul q d (var 0) a)

def target (q d : PTm n) := pairT (identity q d) (identity q d)
def inv (q d a : PTm n) := lookup key (size q d) (pairT q (pairT d a)) (target q d)

ipra_subst target [subst_identity]
ipra_subst inv [subst_lookup,subst_size,subst_target]

theorem key_at (q d a b : PTm n) :
    Γ ⊢[PRAAx] inst2 key b (pairT q (pairT d a)) ≐ pairT (mul q d a b) (mul q d b a) := by
  ipra_eval [key,subst_mul]

def inversePair (q d a b : PTm n) :=
  lt b (size q d) ⋏ (mul q d a b ≐ identity q d) ⋏ (mul q d b a ≐ identity q d)

def isUnit (q d a : PTm n) := lt a (size q d) ⋏ inversePair q d a (inv q d a)

ipra_subst inversePair [subst_size,subst_mul,subst_identity]
ipra_subst isUnit [subst_size,subst_inversePair,subst_inv]

theorem unit_of_inverse (ha : Γ ⊢[PRAAx] lt a (size q d))
    (hb : Γ ⊢[PRAAx] inversePair q d a b) :
    Γ ⊢[PRAAx] isUnit q d a := by
  have pair := (key_at q d a b).eqTrans (Common.congrPairT hb.andE₂.andE₁ hb.andE₂.andE₂)
  have found := LeanProofs.IPRA.Foundations.FiniteKeyLookup.hit hb.andE₁ pair
  have both := (key_at q d a (inv q d a)).eqSymm.eqTrans found.andE₂
  exact .andI ha (.andI found.andE₁ (.andI
    ((fst_pair _ _).eqSymm.eqTrans ((congrFst both).eqTrans (fst_pair _ _)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd both).eqTrans (snd_pair _ _)))))

theorem identity_unit (d : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] isUnit q d (identity q d) := by
  have hi := identity_lt d hq
  have e := identity_mul hq hi
  exact unit_of_inverse hi (.andI hi (.andI e e))

theorem inverse_unit (ha : Γ ⊢[PRAAx] isUnit q d a) :
    Γ ⊢[PRAAx] isUnit q d (inv q d a) :=
  unit_of_inverse ha.andE₂.andE₁ (.andI ha.andE₁ (.andI ha.andE₂.andE₂.andE₂ ha.andE₂.andE₂.andE₁))

#print axioms unit_of_inverse
#print axioms identity_unit
#print axioms inverse_unit

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
