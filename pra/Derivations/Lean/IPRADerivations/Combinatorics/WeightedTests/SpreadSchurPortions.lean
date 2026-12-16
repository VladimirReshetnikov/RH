import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCutoff

/-! # Sum the normalized contributions on a frame -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr frame W V K : PTm 2} {N J L R z a h x v y D B i t l r : PTm n}

private theorem common_scale (t l r : PTm n) {T : PTm n}
    (scale : Γ ⊢[PRAAx] T ≐ positive (portion tag addr frame V N t l r z a h v))
    (p : Γ ⊢[PRAAx] shares tag addr frame W V K N z a h x v y D B) :
    Γ ⊢[PRAAx] le (T*(D*portion tag addr frame W N t l r z a h x))
      (B*inst2 K l y*portion tag addr frame V N t l r z a h v) := by
  unfold portion mass
  ipra_sum_lin on N [hi] with [p,scale] using [subst_positive,subst_portion,subst_shares,subst_inst2]
  exact le_congr (congrMul scale.eqSymm (.eqRefl _)) (.eqRefl _)
    (restricted_share _ _ _ (share_at p hi))

theorem frame_bound (t l r : PTm n)
    (p : Γ ⊢[PRAAx] shares tag addr frame W V K N z a h x v y D B) :
    Γ ⊢[PRAAx] le (D*portion tag addr frame W N t l r z a h x) (B*inst2 K l y) := by
  let M := portion tag addr frame V N t l r z a h v
  apply Common.mul_cancel_le (one_le_positive M)
  refine le_trans (b := B*inst2 K l y*M) ?_
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ (le_positive M)))
  exact common_scale t l r (.eqRefl _) p

theorem count_frames (t l : PTm n)
    (range : Γ ⊢[PRAAx] covers frame N R h)
    (p : Γ ⊢[PRAAx] shares tag addr frame W V K N z a h x v y D B) :
    Γ ⊢[PRAAx] le (D*mass addr (cell tag W) N l a (pairT t (pairT z x)))
      (R*B*inst2 K l y) := by
  have sum := partition frame (cell addr (cell tag W)) N R h
    (pairT l (pairT a (pairT t (pairT z x)))) range
  refine le_congr (congrMul (.eqRefl _) sum) (mul_assoc _ _ _).eqSymm ?_
  ipra_sum_lin on R [hr] with [p] using [subst_shares,subst_inst2]
  ipra_rw [body_at]
  exact frame_bound _ _ _ p

theorem packing (J L : PTm n) (range : Γ ⊢[PRAAx] covers frame N R h)
    (p : Γ ⊢[PRAAx] shares tag addr frame W V K N z a h x v y D B) :
    Γ ⊢[PRAAx] bounded tag addr W K N J L z a x y D (R*B) := by
  unfold bounded
  ipra_enter [_ht] with [range,p] using [subst_covers,subst_shares,subst_row]
  unfold row
  ipra_enter [_hl] with [range,p] using [subst_mass,subst_inst2,subst_covers,subst_shares]
  exact count_frames _ _ range p

#print axioms packing

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
