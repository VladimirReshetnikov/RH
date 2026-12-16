import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurRefine

/-! # Frame counting with any refining code -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr frame W V K : PTm 2} {N J L R z a h x v y D B i t l r : PTm n}

variable {F : PTm 2} {u : PTm n}

private theorem positive_mono {a b : PTm n} (p : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (positive a) (positive b) :=
  le_congr (pw_one _) (.eqRefl _)
    (positive_le (one_le_positive b) (le_congr (pw_one a).eqSymm (.eqRefl _)
      (le_trans p (le_positive b))))

theorem refine_shares (hF : Γ ⊢[PRAAx] refines tag addr frame F N z a h u)
    (p : Γ ⊢[PRAAx] shares tag addr F W V K N z a u x v y D B) :
    Γ ⊢[PRAAx] shares tag addr frame W V K N z a h x v y D B := by
  unfold shares
  ipra_enter [hi] with [hF,p] using [subst_share,subst_shares,subst_refines]
  exact le_trans (mul_le_mul_right _ (positive_mono (refine_portion _ _ hF hi))) (share_at p hi)

theorem frame_count (J L : PTm n) (range : Γ ⊢[PRAAx] covers frame N R h)
    (hF : Γ ⊢[PRAAx] refines tag addr frame F N z a h u)
    (p : Γ ⊢[PRAAx] shares tag addr F W V K N z a u x v y D B) :
    Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D (R*B) :=
  packing J L range (refine_shares hF p)

#print axioms frame_count

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
