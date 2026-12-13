import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionEquivariance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionReconstruction

/-! Compile arbitrary generators to an orthogonal level kernel. Summing the normalized seed retains exactly the column space and its computed rank. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadMatrixTrace (same chain flip star post pre tr trace_eq)
open SpreadProjectionPairing (orthogonal)
open SpreadSplit.RegularFrame (contains)
open SpreadPacketAction

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generate (r : PTm 2) (A G K C y : PTm n) := seed (range r A G K C y) G (K*C)
ipra_subst generate

theorem transfer (P Q M : PTm n) (e : Γ ⊢[PRAAx] same P Q M M)
    (o : Γ ⊢[PRAAx] orthogonal Q M) :
    Γ ⊢[PRAAx] orthogonal P M :=
  .andI (chain (star e) (chain o.andE₁ (flip e)))
    (chain (post P M e) (chain (pre Q M e) (chain o.andE₂ (flip e))))

variable (r p q : PTm 2) (A G K C y : PTm n)
  (hg : Γ ⊢[PRAAx] le one G) (hk : Γ ⊢[PRAAx] le one K)
  (a : Γ ⊢[PRAAx] laws r p q G C y) (h : Γ ⊢[PRAAx] labels p q G y)

include hg hk a h

theorem generated_range :
    Γ ⊢[PRAAx] same (kernel r (generate r A G K C y) G K C y) (range r A G K C y) (K*C) (K*C) :=
  reconstruct _ _ _ _ _ _ _ _ hg hk a (range_fixed _ _ _ _ _ _ _ _ hk a h)
    (range_projection _ _ _ _ _ _)

theorem generated_projection :
    Γ ⊢[PRAAx] orthogonal (kernel r (generate r A G K C y) G K C y) (K*C) :=
  transfer _ _ _ (generated_range _ _ _ _ _ _ _ _ hg hk a h) (range_projection _ _ _ _ _ _)

theorem generated_dimension :
    Γ ⊢[PRAAx] tr (kernel r (generate r A G K C y) G K C y) (K*C) ≐
      naturalPoint (rank (kernel r A G K C y) (K*C) (K*C)) :=
  (trace_eq (generated_range _ _ _ _ _ _ _ _ hg hk a h)).eqTrans (range_dimension _ _ _ _ _ _)

theorem generated_columns :
    Γ ⊢[PRAAx] contains (kernel r (generate r A G K C y) G K C y) (kernel r A G K C y) (K*C) (K*C) :=
  chain (post _ _ (generated_range _ _ _ _ _ _ _ _ hg hk a h)) (range_columns _ _ _ _ _ _)

#print axioms transfer
#print axioms generated_range
#print axioms generated_projection
#print axioms generated_dimension
#print axioms generated_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
