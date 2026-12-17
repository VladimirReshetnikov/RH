import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTest
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeSimultaneous
import IPRADerivations.Combinatorics.IndexSwap

/-! # Place the identity first and test both matrix tuples

Swap zero with the identity code before filtering. The same swap
maps any valid code back to its position in the unfiltered list. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Combinatorics.IndexSwap (swap subst_swap swap_lt swap_left twice)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j : PTm n}

def switch (q p d f a : PTm n) := swap zero (origin q p d f) a
def args (q p d f : PTm n) := pairT (pairT q p) (pairT d f)
def checks (q p d f v : PTm n) :=
  pairT (Tuple.check q d f (left p d f v)) (Tuple.check p d f (right p d f v))
def pass : PTm n := pairT (pairT one one) (pairT one one)

ipra_subst switch [subst_swap,subst_origin]
ipra_subst args
ipra_subst checks [Tuple.subst_check,subst_left,subst_right]
ipra_subst pass

def keep : PTm 2 :=
  let q := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  let d := fstT (sndT (var 1))
  let f := sndT (sndT (var 1))
  eqb (checks q p d f (switch q p d f (var 0))) pass

theorem keep_at (q p d f a : PTm n) :
    Γ ⊢[PRAAx] inst2 keep a (args q p d f) ≐ eqb (checks q p d f (switch q p d f a)) pass := by
  ipra_eval [keep,args,subst_eqb,subst_checks,subst_switch,subst_pass]

theorem kept_valid (h : Γ ⊢[PRAAx] neg (inst2 keep a (args q p d f) ≐ zero)) :
    Γ ⊢[PRAAx] valid q p d f (switch q p d f a) := by
  ipra_rw [keep_at] at h using [subst_eqb]
  have pair := Tuple.split (Tuple.read_eqb h)
  exact .andI (Tuple.check_valid pair.andE₁) (Tuple.check_valid pair.andE₂)

theorem valid_kept (h : Γ ⊢[PRAAx] valid q p d f (switch q p d f a)) :
    Γ ⊢[PRAAx] neg (inst2 keep a (args q p d f) ≐ zero) := by
  have e := (keep_at q p d f a).eqTrans (eqb_of_eq
    (Common.congrPairT (Tuple.valid_check h.andE₁) (Tuple.valid_check h.andE₂)))
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

theorem switch_twice (q p d f a : PTm n) :
    Γ ⊢[PRAAx] switch q p d f (switch q p d f a) ≐ a := twice _ _ _

theorem switch_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valid q p d f a) :
    Γ ⊢[PRAAx] lt (switch q p d f a) (pw (q*p) (d*d*f)) := by
  have pos := le_trans Common.one_le_two hp
  have bound := valid_lt pos h
  exact swap_lt (le_trans (Common.one_le_succ _) bound)
    (valid_lt pos (origin_valid d f hq hp)) bound

theorem switch_zero (q p d f : PTm n) :
    Γ ⊢[PRAAx] switch q p d f zero ≐ origin q p d f := swap_left _ _

#print axioms kept_valid
#print axioms valid_kept
#print axioms switch_lt

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
