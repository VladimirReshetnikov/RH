import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.FiniteImageIndicators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTwistInjection

/-! # Enumerating every rectangular correction by a first row and a tail -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedInverse
open LeanProofs.IPRA.Foundations.FiniteImageIndicators (separates)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta fst_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l t D T Z i j : PTm n}

def twistData (p k l t D T Z : PTm n) := dims p k l t (pairT (pairT D T) Z)

def twistBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let p := fstT a
  let t := sndT b
  let c := sndT (var 1)
  let d := fstT c
  let r := size p one t
  lineTwist p (sndT a) (fstT b) t (fstT d) (sndT d) (sndT c) (rem (var 0) r) (quo (var 0) r)

ipra_subst twistData [subst_dims]

theorem twistBody_at (p k l t D T Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 twistBody i (twistData p k l t D T Z) ≐
      lineTwist p k l t D T Z (rem i (size p one t)) (quo i (size p one t)) := by
  ipra_eval [twistBody,twistData,dims,subst_lineTwist,subst_size]

theorem vertical_size {m : PTm n} (p t : PTm n) (hk : Γ ⊢[PRAAx] k ≐ m+l) :
    Γ ⊢[PRAAx] size p k t ≐ size p l t * size p m t :=
  (congrAp2 powF (.eqRefl _) (vertical_radix p hk)).eqTrans (pw_mul_bases _ _ _)

theorem twistBody_range (k l t D T Z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] boundedRange twistBody (size p k t) (twistData p k l t D T Z) := by
  unfold boundedRange boundedInto
  ipra_enter [_hi] with [hp] using [subst_size,subst_twistData,subst_inst2]
  ipra_rw [twistBody_at]
  exact twist_lt _ _ _ _ _ _ _ hp

theorem twistBody_injective (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (c : Γ ⊢[PRAAx] companion p k D) (d : Γ ⊢[PRAAx] frameTest p k k D ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (size p k t)) (hj : Γ ⊢[PRAAx] lt j (size p k t))
    (e : Γ ⊢[PRAAx] inst2 twistBody i (twistData p k l t D T Z) ≐
      inst2 twistBody j (twistData p k l t D T Z)) : Γ ⊢[PRAAx] i ≐ j := by
  have u := le_trans Common.one_le_two hp
  have r := Common.pos_of_one_le (zero_lt one t u)
  have m := vertical_size p t hk
  have h := lineTwist_injective hp hk c d (div_mod_at r).andE₂ (div_mod_at r).andE₂
    (fst_lt r (lt_congr (.eqRefl _) m hi)) (fst_lt r (lt_congr (.eqRefl _) m hj))
    ((twistBody_at _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (twistBody_at _ _ _ _ _ _ _ _)))
  exact (pair_eta r i).eqTrans ((congrAdd (congrMul h.andE₂ (.eqRefl _)) h.andE₁).eqTrans (pair_eta r j).eqSymm)

theorem twistBody_permutation (t T Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] k ≐ one+l) (c : Γ ⊢[PRAAx] companion p k D)
    (d : Γ ⊢[PRAAx] frameTest p k k D ≐ one) :
    Γ ⊢[PRAAx] boundedInjective twistBody (size p k t) (twistData p k l t D T Z) := by
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (size p k t)) ⟶
    separates twistBody (Syn.shift (size p k t)) (Syn.shift (twistData p k l t D T Z)) (var 0))
  unfold separates
  ipra_enter [hi,hj,e] with [hp,hk,c,d] using
    [subst_size,subst_frameTest,subst_twistData,subst_companion,subst_inst2]
  exact twistBody_injective hp hk c d hi hj e

#print axioms twistBody_range
#print axioms twistBody_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
