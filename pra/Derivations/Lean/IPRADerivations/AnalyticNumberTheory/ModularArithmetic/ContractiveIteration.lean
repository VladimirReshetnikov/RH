import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics

/-! # A fixed point modulo a variable power

For any congruence-preserving operation f, the iteration
x ↦ b + p f(x) gains one digit per step. The modulus need not
be prime and the iteration count is an iPRA term. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open GRH (rem_add_congr rem_add_mul')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def PreservesResidues (f : PTm 2) : Prop :=
  ∀ {k : ℕ} {Δ : List (Fm PTm k)} (m a x y : PTm k), (Δ ⊢[PRAAx] le one m) →
    (Δ ⊢[PRAAx] rem x m ≐ rem y m) →
    (Δ ⊢[PRAAx] rem (inst2 f x a) m ≐ rem (inst2 f y a) m)

theorem scale_residues (p m x y : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le one m) (eq : Γ ⊢[PRAAx] rem x m ≐ rem y m) :
    Γ ⊢[PRAAx] rem (p*x) (m*p) ≐ rem (p*y) (m*p) := by
  have pos := Common.pos_of_one_le (Common.one_le_mul m p hm hp)
  have reduce (w : PTm n) : Γ ⊢[PRAAx] rem (p*w) (m*p) ≐ rem (p * rem w m) (m*p) := by
    have split := (div_mod_at (x := w) (Common.pos_of_one_le hm)).andE₁
    refine Prf.eqTrans ?_ (rem_add_mul' (q := quo w m) pos)
    apply congrAp2 remF _ (.eqRefl _)
    refine (congrMul (.eqRefl _) split).eqTrans ?_
    ipra_ring
  exact (reduce x).eqTrans ((congrAp2 remF (congrMul (.eqRefl _) eq) (.eqRefl _)).eqTrans
    (reduce y).eqSymm)

private def contractionStep (f : PTm 2) : PTm 3 :=
  let p := fstT (var 2)
  let b := fstT (sndT (var 2))
  let a := sndT (sndT (var 2))
  b + p * inst2 f (var 1) a

def contraction (f : PTm 2) (p b a k : PTm n) :=
  ap2 (rec2 zero (contractionStep f)) k (pairT p (pairT b a))

ipra_subst contraction [subst_ap2]

theorem contraction_succ (f : PTm 2) (p b a k : PTm n) :
    Γ ⊢[PRAAx] contraction f p b a (succ k) ≐ b + p * inst2 f (contraction f p b a k) a := by
  refine (rec2_succ zero (contractionStep f) k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (contractionStep f) k (contraction f p b a k) (pairT p (pairT b a)) ≐ _
  ipra_eval [contractionStep,subst_inst2]
  exact congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrInst2 f (.eqRefl _)
    ((congrSnd (snd_pair p (pairT b a))).eqTrans (snd_pair b a))))

theorem contraction_fixed (f : PTm 2) (hf : PreservesResidues f)
    (p b a k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let u := contraction f p b a k
    Γ ⊢[PRAAx] rem u (pw p k) ≐ rem (b + p * inst2 f u a) (pw p k) := by
  dsimp only
  ipra_induct k using [subst_contraction,subst_inst2,rem,pw]
  · ipra_rw [pw_zero,Euler.rem_one,Euler.rem_one] using [rem]
  · ipra_step [ih] with [hp] using [subst_contraction,subst_inst2,rem,pw]
    ipra_scope i sh Δ shifting [p,b,a]
    have pos := pw_one_le hp i
    ipra_rw [contraction_succ,pw_succ] using [rem,subst_inst2]
    exact rem_add_congr (Common.pos_of_one_le (Common.one_le_mul _ _ pos hp)) (.eqRefl _)
      (scale_residues _ _ _ _ hp pos (hf _ _ _ _ pos ih))

#print axioms subst_contraction
#print axioms contraction_succ
#print axioms scale_residues
#print axioms contraction_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
