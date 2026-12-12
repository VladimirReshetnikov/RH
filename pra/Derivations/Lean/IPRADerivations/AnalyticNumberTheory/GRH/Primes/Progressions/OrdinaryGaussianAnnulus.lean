import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianAnnulusChoice

/-! The maximizer has score gap zero. Replace this entry by the
last gap, then search over N constraints for N+1 input entries.
The same result covers N = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteAvoidance
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b A j N p i : PTm n}

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable (d R : PTm 2)

def packed (N p x : PTm n) := pairT N (pairT p x)

def reduced : PTm 2 :=
  let p := fstT (sndT (var 1))
  inst2 d (sel (eqb (var 0) p) (fstT (var 1)) (var 0)) (sndT (sndT (var 1)))

def choose_zero (N p A x y : PTm n) := choose (reduced d) R N A (packed N p x) y

ipra_subst packed
ipra_subst choose_zero [subst_choose,subst_packed]

theorem reduced_at (i N p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (reduced d) i (packed N p x) ≐ inst2 d (sel (eqb i p) N i) x := by
  unfold packed
  ipra_eval [reduced,sel]
  change Γ ⊢[PRAAx] inst2 d (sel (eqb i (fstT (sndT (pairT N (pairT p x)))))
      (fstT (pairT N (pairT p x))) i) (sndT (sndT (pairT N (pairT p x)))) ≐ _
  ipra_rw [snd_pair,fst_pair,snd_pair,fst_pair] using [sel]

theorem chosen_at (N A x y : PTm n) (h : Γ ⊢[PRAAx] increasing R (succ N) y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let j := choose d R N A x y
    Γ ⊢[PRAAx] outside (inst2 d i x) A (inst2 R j y) (inst2 R (succ j) y) := by
  exact split ((bad_at d R i _ _ _ _).eqSymm.eqTrans (good_at _ (detect d R N A x y h) hi))

theorem zero_outside (A v w : PTm n) : Γ ⊢[PRAAx] outside zero A v w := by
  unfold outside
  ipra_rw [zero_mul,zero_mul,zero_mul,zero_mul]
  ipra_rcases lt_or_le zero A as z | z
  · exact .orI₂ z
  · exact .orI₁ z

theorem chosen_zero_at (N p A x y : PTm n)
    (h : Γ ⊢[PRAAx] increasing R (succ N) y)
    (hp : Γ ⊢[PRAAx] le p N) (z : Γ ⊢[PRAAx] inst2 d p x ≐ zero)
    (hi : Γ ⊢[PRAAx] le i N) :
    let j := choose_zero d R N p A x y
    Γ ⊢[PRAAx] outside (inst2 d i x) A (inst2 R j y) (inst2 R (succ j) y) := by
  dsimp only [choose_zero]
  ipra_rcases eq_or_ne i p as e | e with [hp,z,h,hi]
  · ipra_rw [e,z] using [subst_outside]
    exact zero_outside _ _ _
  ipra_rcases lt_or_eq_of_le hi as w | w with [hp,h,e]
  · have r := chosen_at (reduced d) R N A (packed N p x) y h w
    ipra_rw [reduced_at d,sel_zero (eqb_of_ne e)] at r using [subst_outside]
    exact r
  ipra_rcases lt_or_eq_of_le hp as u | u with [h,e,w]
  · have r := chosen_at (reduced d) R N A (packed N p x) y h u
    ipra_rw [reduced_at d,sel_one (eqb_of_eq (.eqRefl p))] at r using [subst_outside]
    ipra_rw [w] using [subst_outside]
    exact r
  · exact .botE _ (e.impE (w.eqTrans u.eqSymm))

theorem choice_zero (N p A x y : PTm n)
    (h : Γ ⊢[PRAAx] increasing R (succ N) y)
    (hp : Γ ⊢[PRAAx] le p N) (z : Γ ⊢[PRAAx] inst2 d p x ≐ zero) :
    let j := choose_zero d R N p A x y
    Γ ⊢[PRAAx] lt j (succ N) ⋏ clear d R (succ N) j A x y := by
  intro j
  refine .andI (choice (reduced d) R N A (packed N p x) y h).andE₁ ?_
  unfold j
  ipra_enter [hi] with [h,hp,z] using [subst_increasing,subst_outside,subst_choose_zero]
  exact chosen_zero_at d R _ _ _ _ _ h hp z (Common.le_of_lt_succ hi)

#print axioms chosen_zero_at
#print axioms choice_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates.Annulus
