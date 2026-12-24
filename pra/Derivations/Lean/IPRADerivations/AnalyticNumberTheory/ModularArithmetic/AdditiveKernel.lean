import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerKernel

/-! # Multiples in an additive kernel of residue labels

Stability under translation by a single element suffices for all its
natural multiples to carry the label of zero. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m x y p k : PTm n}

def kernelAt (L : PTm 2) (m w x : PTm n) :=
  inst2 L (rem x m) w ≐ inst2 L zero w
ipra_subst kernelAt [subst_inst2,rem,subst_ap2]

def kernelStep (L : PTm 2) (m w x : PTm n) :=
  Fm.all (kernelAt L (Syn.shift m) (Syn.shift w) (var 0) ⟶
    kernelAt L (Syn.shift m) (Syn.shift w) (var 0 + Syn.shift x))
ipra_subst kernelStep [subst_kernelAt]

def additiveKernel (L : PTm 2) (m w : PTm n) :=
  Fm.all (kernelAt L (Syn.shift m) (Syn.shift w) (var 0) ⟶
    kernelStep L (Syn.shift m) (Syn.shift w) (var 0))
ipra_subst additiveKernel [subst_kernelAt,subst_kernelStep]

private theorem apply_step (L : PTm 2) (w a : PTm n)
    (step : Γ ⊢[PRAAx] kernelStep L m w x) (ha : Γ ⊢[PRAAx] kernelAt L m w a) :
    Γ ⊢[PRAAx] kernelAt L m w (a+x) := by
  ipra_elim step at a with [ha] using [kernelStep,subst_kernelAt]

theorem zero_multiples_of_step (L : PTm 2) (w : PTm n)
    (step : Γ ⊢[PRAAx] kernelStep L m w x) :
    Γ ⊢[PRAAx] zeroMultiples L m w x := by
  unfold zeroMultiples
  have shift : Syn.shift (inst2 L zero w) = inst2 L zero (Syn.shift w) := by
    simp only [Syn.shift, subst_inst2, ConciseIPRA.PTm.subst_zero]
  rw [shift]
  change Γ ⊢[PRAAx] Fm.all (kernelAt L (Syn.shift m) (Syn.shift w) (var 0 * Syn.shift x))
  ipra_qfind [subst_kernelAt]
  · exact congrInst2 L ((rem_of_eq (zero_mul x)).eqTrans (rem_zero m)) (.eqRefl w)
  · ipra_step [ih] with [step] using [subst_kernelStep]
    exact (congrInst2 L (rem_of_eq (succ_mul (var 0) (Syn.shift x))) (.eqRefl _)).eqTrans
      (apply_step L _ _ step ih)

theorem zero_multiples_of_add (L : PTm 2) (w : PTm n)
    (closed : Γ ⊢[PRAAx] additiveKernel L m w) (hx : Γ ⊢[PRAAx] kernelAt L m w x) :
    Γ ⊢[PRAAx] zeroMultiples L m w x := by
  refine zero_multiples_of_step L w ?_
  unfold additiveKernel at closed
  ipra_elim closed at x with [hx] using [subst_kernelAt,subst_kernelStep]

theorem trivial_additive_kernel (L : PTm 2) (w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (detect : Γ ⊢[PRAAx] neg (kernelAt L (pw p (succ k)) w y))
    (closed : Γ ⊢[PRAAx] additiveKernel L (pw p (succ k)) w)
    (hx : Γ ⊢[PRAAx] kernelAt L (pw p (succ k)) w x) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) x :=
  trivial_kernel L w hp hy detect (zero_multiples_of_add L w closed hx)

#print axioms subst_kernelAt
#print axioms subst_kernelStep
#print axioms subst_additiveKernel
#print axioms zero_multiples_of_step
#print axioms zero_multiples_of_add
#print axioms trivial_additive_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
