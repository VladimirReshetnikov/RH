import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTuple
import IPRADerivations.Foundations.BoundedSyntax

/-! # A primitive-recursive test for tuples of invertible matrices

Each slot compares the two inverse products to the identity and
checks both code bounds. One bounded product checks all slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_elim one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d f a b v i j : PTm n}

theorem split {a b x y : PTm n} (h : Γ ⊢[PRAAx] pairT a b ≐ pairT x y) :
    Γ ⊢[PRAAx] (a ≐ x) ⋏ (b ≐ y) :=
  .andI ((fst_pair _ _).eqSymm.eqTrans ((congrFst h).eqTrans (fst_pair _ _)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd h).eqTrans (snd_pair _ _)))

theorem read_eqb {a b : PTm n} (h : Γ ⊢[PRAAx] neg (eqb a b ≐ zero)) :
    Γ ⊢[PRAAx] a ≐ b :=
  .orE (eq_or_ne a b) .hyp0 (.botE _ (h.wk.impE (eqb_of_ne .hyp0)))

def record (q d a : PTm n) :=
  let b := inv q d a
  pairT (pairT (ltBit a (size q d)) (ltBit b (size q d))) (pairT (mul q d a b) (mul q d b a))

def expected (q d : PTm n) := pairT (pairT one one) (target q d)

ipra_subst record [subst_inv,subst_ltBit,subst_size,subst_mul]
ipra_subst expected [subst_target]

theorem record_unit (h : Γ ⊢[PRAAx] record q d a ≐ expected q d) :
    Γ ⊢[PRAAx] isUnit q d a := by
  have both := split h
  have bounds := split both.andE₁
  exact .andI ((lt_bit_one_iff _ _).iffMp bounds.andE₁)
    (.andI ((lt_bit_one_iff _ _).iffMp bounds.andE₂) (split both.andE₂))

theorem unit_record (h : Γ ⊢[PRAAx] isUnit q d a) :
    Γ ⊢[PRAAx] record q d a ≐ expected q d :=
  Common.congrPairT (Common.congrPairT ((lt_bit_one_iff _ _).iffMpr h.andE₁)
    ((lt_bit_one_iff _ _).iffMpr h.andE₂.andE₁)) (Common.congrPairT h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂)

def testSlot : PTm 2 :=
  let q := fstT (var 1)
  let d := fstT (sndT (var 1))
  let a := sndT (sndT (var 1))
  eqb (record q d (get q d a (var 0))) (expected q d)

theorem testSlot_at (q d a j : PTm n) :
    Γ ⊢[PRAAx] inst2 testSlot j (pairT q (pairT d a)) ≐ eqb (record q d (get q d a j)) (expected q d) := by
  ipra_eval [testSlot,subst_eqb,subst_record,subst_expected,subst_get]

def check (q d f a : PTm n) :=
  pairT (ltBit a (limit q d f)) (allB testSlot f (pairT q (pairT d a)))

ipra_subst check [subst_ltBit,subst_limit,allB]

theorem check_valid (h : Γ ⊢[PRAAx] check q d f a ≐ pairT one one) :
    Γ ⊢[PRAAx] valid q d f a := by
  have both := split h
  have all := both.andE₂
  refine .andI ((lt_bit_one_iff _ _).iffMp both.andE₁) ?_
  ipra_enter [hj] with [all] using [subst_isUnit,subst_get,allB]
  have t := all_elim testSlot all hj
  ipra_rw [testSlot_at] at t using [subst_eqb]
  exact record_unit (read_eqb t)

theorem valid_check (h : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] check q d f a ≐ pairT one one := by
  refine Common.congrPairT ((lt_bit_one_iff _ _).iffMpr h.andE₁) (all_intro testSlot ?_)
  ipra_enter [hj] with [h] using [subst_valid]
  have e := (testSlot_at _ _ _ _).eqTrans (eqb_of_eq (unit_record (get_unit h hj)))
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

#print axioms check_valid
#print axioms valid_check

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
