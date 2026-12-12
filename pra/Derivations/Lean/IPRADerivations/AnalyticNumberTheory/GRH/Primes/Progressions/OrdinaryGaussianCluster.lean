import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakNear
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianAnnulus

/-! Compute a single index in the radius schedule for the entire
finite list. The winner contributes zero loss, so the number of
candidate intervals need only equal the number of points. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lossBody (X Y : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let p := sndT (var 1)
  loss (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (sndT (sndT z))
    (inst2 X (var 0) p) (inst2 Y (var 0) p)

def lossData (C D x y p : PTm n) := pairT (pairT (pairT C D) (pairT x y)) p
ipra_subst lossData

private theorem read_loss (X Y : PTm 2) (C D x y p i : PTm n) :
    Γ ⊢[PRAAx] inst2 (lossBody X Y) i (lossData C D x y p) ≐
      loss C D x y (inst2 X i p) (inst2 Y i p) := by
  ipra_eval [lossBody,lossData]
  change Γ ⊢[PRAAx] loss C D x y (inst2 X i _) (inst2 Y i _) ≐ _
  ipra_rw [snd_pair] using [subst_loss]

def cluster (X Y R : PTm 2) (C D k p q : PTm n) :=
  let a := peak X Y C D k p
  Annulus.choose_zero (lossBody X Y) R k a (D*D)
    (lossData C D (inst2 X a p) (inst2 Y a p) p) q

ipra_subst cluster [Annulus.subst_choose_zero,subst_lossData,subst_peak]

theorem cluster_at (X Y R : PTm 2) (C D k p q i : PTm n)
    (h : Γ ⊢[PRAAx] Annulus.increasing R (succ k) q) (hi : Γ ⊢[PRAAx] le i k) :
    let a := peak X Y C D k p
    let j := cluster X Y R C D k p q
    let z := loss C D (inst2 X a p) (inst2 Y a p) (inst2 X i p) (inst2 Y i p)
    Γ ⊢[PRAAx] lt j (succ k) ⋏ Annulus.outside z (D*D) (inst2 R j q) (inst2 R (succ j) q) := by
  intro a j z
  let s := lossData C D (inst2 X a p) (inst2 Y a p) p
  have ha := peak_le (Γ := Γ) X Y C D k p
  have hz : Γ ⊢[PRAAx] inst2 (lossBody X Y) a s ≐ zero :=
    (read_loss X Y _ _ _ _ _ _).eqTrans (loss_zero _ _ _ _)
  refine .andI (Annulus.choice_zero (lossBody X Y) R k a (D*D) s q h ha hz).andE₁ ?_
  have t := Annulus.chosen_zero_at (lossBody X Y) R k a (D*D) s q h ha hz hi
  unfold s at t
  ipra_rw [read_loss] at t using [Annulus.subst_outside,Annulus.subst_choose_zero]
  exact t

#print axioms cluster_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
