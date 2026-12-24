import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveKernel
import IPRADerivations.Core.IntOrder
import IPRADerivations.DiophantineNumberTheory.ThueGrid

/-! # Detecting a signed multiple by comparing its two labels

A difference of labels need not itself be a label. Translation
invariance of equality suffices to detect the absolute difference
and every multiple of it. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (ad_cases)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m x y p k : PTm n}

def labelAt (L : PTm 2) (m w x : PTm n) := inst2 L (rem x m) w
ipra_subst labelAt [subst_inst2,rem,subst_ap2]

def translationAt (L : PTm 2) (m w x : PTm n) :=
  Fm.all (Fm.iff
    (labelAt L (Syn.shift m) (Syn.shift w) (var 0 + Syn.shift x) ≐
      labelAt L (Syn.shift m) (Syn.shift w) (var 0))
    (kernelAt L (Syn.shift m) (Syn.shift w) (Syn.shift x)))
ipra_subst translationAt [Fm.iff,subst_labelAt,subst_kernelAt]

theorem translate_label (L : PTm 2) (w a : PTm n) (law : Γ ⊢[PRAAx] translationAt L m w x) :
    Γ ⊢[PRAAx] Fm.iff (labelAt L m w (a+x) ≐ labelAt L m w a) (kernelAt L m w x) := by
  ipra_elim law at a using [translationAt,Fm.iff,subst_labelAt,subst_kernelAt]

theorem translation_step (L : PTm 2) (w : PTm n) (law : Γ ⊢[PRAAx] translationAt L m w x)
    (hit : Γ ⊢[PRAAx] kernelAt L m w x) :
    Γ ⊢[PRAAx] kernelStep L m w x := by
  unfold kernelStep
  ipra_enter [ha] with [law,hit] using [subst_translationAt,subst_kernelAt]
  exact ((translate_label L _ (var 0) law).iffMpr hit).eqTrans ha

theorem signed_kernel (L : PTm 2) (w : PTm n) (z : ZT n)
    (law : Γ ⊢[PRAAx] translationAt L m w (zabs z))
    (same : Γ ⊢[PRAAx] labelAt L m w z.pos ≐ labelAt L m w z.neg) :
    Γ ⊢[PRAAx] kernelAt L m w (zabs z) := by
  ipra_cases (ad_cases z.pos z.neg) as [a,b] with [law,same]
  · exact (translate_label L w z.pos law).iffMp
      ((congrInst2 L (rem_of_eq a.eqSymm) (.eqRefl w)).eqTrans same.eqSymm)
  · exact (translate_label L w z.neg law).iffMp
      ((congrInst2 L (rem_of_eq b.eqSymm) (.eqRefl w)).eqTrans same)

theorem signed_multiple (L : PTm 2) (w : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (detect : Γ ⊢[PRAAx] neg (kernelAt L (pw p (succ k)) w y))
    (law : Γ ⊢[PRAAx] translationAt L (pw p (succ k)) w (zabs z))
    (same : Γ ⊢[PRAAx] labelAt L (pw p (succ k)) w z.pos ≐ labelAt L (pw p (succ k)) w z.neg) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs z) :=
  trivial_kernel L w hp hy detect (zero_multiples_of_step L w
    (translation_step L w law (signed_kernel L w z law same)))

#print axioms subst_labelAt
#print axioms subst_translationAt
#print axioms translate_label
#print axioms translation_step
#print axioms signed_kernel
#print axioms signed_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
