import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFactors

/-! # Interpolation products for ordered frames

For any positive radix Q the product of Q^b − Q^h over h < j
vanishes for j > b. Raising b by one gives a two-term recursion.
Only the arithmetic of natural numbers is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
  (choicesBody choices_at count count_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q b j : PTm n}

def frames (q b j : PTm n) := ap2 (prodF choicesBody) j (pairT q b)

ipra_subst frames

theorem frames_zero (q b : PTm n) : Γ ⊢[PRAAx] frames q b zero ≐ one := prod_zero _ _

theorem frames_succ (q b j : PTm n) :
    Γ ⊢[PRAAx] frames q b (succ j) ≐ frames q b j * monus (pw q b) (pw q j) :=
  (prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) (choices_at _ _ _))

theorem frames_of_prime (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime q) (h : Γ ⊢[PRAAx] le j b) :
    Γ ⊢[PRAAx] frames q b j ≐ count q b j := (count_product hp h).eqSymm

theorem frames_vanish (q : PTm n) (late : Γ ⊢[PRAAx] lt b j) :
    Γ ⊢[PRAAx] frames q b j ≐ zero :=
  prod_zero_of _ late ((choices_at _ _ _).eqTrans (monus_self _))

theorem scaled_difference (a b c : PTm n) :
    Γ ⊢[PRAAx] monus (a*c) (b*c) ≐ monus a b*c := by
  ipra_cases (lt_or_le a b) as [small,large]
  · have h := le_of_lt small
    exact (mul_le_mul_right c h).eqTrans (mul_eq_zero_of_left h).eqSymm
  refine Common.monus_of_eq ((congrMul (eq_add_of_le large) (.eqRefl _)).eqTrans ?_)
  ipra_ring

theorem shift (q b j : PTm n) :
    Γ ⊢[PRAAx] frames q (succ b) (succ j) ≐
      monus (pw q (succ b)) one * pw q j * frames q b j := by
  ipra_induct j using [subst_frames]
  · ipra_rw* [frames_succ,frames_zero,pw_zero]
    ipra_ring
  ipra_step [ih] using [subst_frames]
  ipra_scope i sh Δ shifting [q,b]
  refine (frames_succ _ _ _).eqTrans ((congrMul ih (Prf.eqTrans
    (congrMonus (pw_succ _ _) (pw_succ _ _)) (scaled_difference _ _ _))).eqTrans ?_)
  ipra_rw [pw_succ q' i,frames_succ q' b' i]
  dsimp only [q',b',i,Syn.shift]
  ipra_ring

private theorem step_factor (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] le j b) :
    Γ ⊢[PRAAx] monus (pw q (succ b)) one * pw q j ≐ monus (pw q b) (pw q j) +
      pw q b * monus (pw q (succ j)) one := by
  have x := (pw_succ q b).eqSymm.eqTrans (eq_add_of_le (pw_one_le hq _))
  have y := (pw_succ q j).eqSymm.eqTrans (eq_add_of_le (pw_one_le hq _))
  have z := eq_add_of_le (pw_le_pw_exp hq hj)
  ipra_lc -(𝔞 (pw q j) * natEq x) + 𝔞 (pw q b) * natEq y + natEq z

theorem recurrence (b j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] frames q (succ b) (succ j) ≐ frames q b (succ j) +
      pw q b * monus (pw q (succ j)) one * frames q b j := by
  refine (shift _ _ _).eqTrans (Prf.eqTrans ?_
    (congrAdd (frames_succ _ _ _).eqSymm (.eqRefl _)))
  ipra_cases (lt_or_le b j) as [late,early] with [hq]
  · ipra_rw! [frames_vanish q late]
  ipra_rw [step_factor hq early]
  ipra_ring

#print axioms recurrence

end LeanProofs.IPRA.Combinatorics.FrameMoments
