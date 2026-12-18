import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaleComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetStages

/-! # Deriving a kernel step from matrix identities

Only the candidate functions enter the hypotheses. The changes of
variables for the nonzero coefficients and for translation by a
solution are constructed here. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t j y z w E : PTm n} {A V W C R T D : PTm 2}

def candidateLaws (U V T : PTm 2) (p m d k j y z : PTm n) :=
  keeps U p m d j y ⋏ affine U U p m d k j y ⋏ covariant U V T p m d k j y z

ipra_subst candidateLaws [subst_keeps,subst_affine,subst_covariant]

theorem cosetStep_of_maps (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rightUnits T D p d z)
    (hA : Γ ⊢[PRAAx] candidateLaws A A T p m d m j y z)
    (hV : Γ ⊢[PRAAx] candidateLaws V W T p m d t j y z)
    (hC : Γ ⊢[PRAAx] candidateLaws C C T p m d m j y z)
    (hb : Γ ⊢[PRAAx] boundedOutputs C p m d j y)
    (hr : Γ ⊢[PRAAx] annihilates V R p m d t (pw p d) j y w)
    (he : Γ ⊢[PRAAx] mul p d t d (inst2 R j w) E ≐ unit p d)
    (hw : Γ ⊢[PRAAx] offset V W p m d t j y E) :
    Γ ⊢[PRAAx] cosetStep A V W C R (scaling T) (scaling D) subtract restore
      p m d t (pw p d) j y w (scaleArgs p m d z) (shape p m d) := by
  have h₁ := le_trans Common.one_le_two hp
  have hs := sections_of_offset h₁ hb hr he hw
  have hv := affine_of_offset h₁ hV.andE₂.andE₁ hw
  refine .andI hr (.andI hs ?_)
  unfold compareAll
  ipra_enter [_hx] with [hp,h,hA,hV,hC,hb,hs,hv,h₁] using [subst_comparison,subst_size,
    subst_shape,subst_scaleArgs,subst_rightUnits,subst_candidateLaws,subst_boundedOutputs,
    subst_sections,subst_affine]
  exact .andI (trial_keeps _ hA.andE₁ hV.andE₁ hC.andE₁)
    (.andI (scale_blocks _ hp h hb hA.andE₂.andE₂ hV.andE₂.andE₂ hC.andE₂.andE₂)
      (pivot_translates _ h₁ hs hA.andE₂.andE₁ hv hC.andE₂.andE₁))

#print axioms cosetStep_of_maps

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
