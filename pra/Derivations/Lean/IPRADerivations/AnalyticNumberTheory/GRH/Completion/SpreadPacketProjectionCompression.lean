import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSliceGram

/-! A packet of K slots per class has an explicit equivariant compression to D slots. Reflect in a packet-generated subspace before restricting. Both the row metric and the Gram action follow from the construction. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowElimination (shape)
open SpreadPacketAction (fixed laws labels left right subst_invariant subst_laws)
open SpreadInducedAction (coisometry)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadRestriction (inclusion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compression (r : PTm 2) (A G D K C y : PTm n) :=
  slice (reflection (range r A G K C y) (K*C)) D K C
ipra_subst compression

theorem compression_shape (r : PTm 2) (A G D K C y : PTm n) :
    Γ ⊢[PRAAx] shape (compression r A G D K C y) (D*C) (K*C) :=
  slice_shape _ _ _ _

theorem compression_rows (r : PTm 2) (A G D K C y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K) :
    Γ ⊢[PRAAx] coisometry (compression r A G D K C y) (D*C) (K*C) :=
  slice_rows _ _ _ _ hd h (range_projection _ _ _ _ _ _)

theorem gram_fixed (r p q : PTm 2) (R G D K C y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (a : Γ ⊢[PRAAx] laws r p q G C y) (w : Γ ⊢[PRAAx] fixed r R G K C y) :
    Γ ⊢[PRAAx] fixed r (gram (slice R D K C) (D*C) (K*C)) G K C y := by
  unfold fixed
  ipra_enter [hg] with [hd,h,a] using [subst_invariant,subst_gram,subst_slice,subst_laws]
  exact slice_gram _ _ _ _ _ _ _ hd h (left _ _ _ _ _ _ _ a hg) (right _ _ _ _ _ _ _ a hg)
    (w.allOpen.wk.impE hg)

theorem compression_fixed (r p q : PTm 2) (A G D K C y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (a : Γ ⊢[PRAAx] laws r p q G C y) (b : Γ ⊢[PRAAx] labels p q G y) :
    Γ ⊢[PRAAx] fixed r (gram (compression r A G D K C y) (D*C) (K*C)) G K C y :=
  gram_fixed _ _ _ _ _ _ _ _ _ hd h a (reflection_fixed _ _ _ _ _ _ _ _ (le_trans hd h) a
    (range_fixed _ _ _ _ _ _ _ _ (le_trans hd h) a b))

#print axioms compression_shape
#print axioms compression_rows
#print axioms gram_fixed
#print axioms compression_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
