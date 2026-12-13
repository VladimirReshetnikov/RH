import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEvaluation

/-! Track the charged element for every conjugate label at once.
The extra accuracy pays for the absolute numerator of the charge.
The computed norm cap is independent of the mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr distance_radius_mono_den)
open GaussianRationalVariableHornerBudget (variation variation_prefix denominator denominator_positive)
open RationalGaussianEmbedding (embed)
open TerminalLatticeMixed (scalar bound multiply_error polynomial cap coordinates coordinate_at
  conjugateValue value_bound)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fine (F c G m d : PTm n) :=
  accuracy (polynomial G m) (radius F m) (succ (scalar c)*d)
def values (F c G m r : PTm n) := coordinates c G m (observed F m r)

ipra_subst fine
ipra_subst values

theorem size_at (F c G m r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] images (values F c G m r) m (cap c G m (radius F m)) := by
  have h := (observed_data F m r hm rank).andE₂.andE₁
  unfold images
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ shifting [F,c,G,m,r]
  ipra_specialize h at i as hz with [hi] using [images]
  exact GaussianRationalReciprocal.bound_congr (coordinate_at _ _ _ _ i hi).eqSymm
    (.eqRefl _) (.eqRefl _) (value_bound _ _ _ _ _ hz)

theorem values_at (F c G m d r s i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le (fine F c G m d) r)
    (hs : Γ ⊢[PRAAx] le (fine F c G m d) s) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] distanceBounded (entry (values F c G m r) i) (entry (values F c G m s) i) one d := by
  have h := Common.one_le_mul _ _ (Common.one_le_succ (scalar c)) hd
  have t := at_label F m (polynomial G m) _ _ _ _ hm rank h hr hs hi
  have e := multiply_error _ _ _ _ _ _ h (bound c) t
  exact distance_congr (coordinate_at _ _ _ _ i hi).eqSymm (coordinate_at _ _ _ _ i hi).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_radius_mono _ _ _ _ _ _ h hd (by ipra_le sl (zero_le d)) e)

theorem values_close (F c G m d r s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le (fine F c G m d) r)
    (hs : Γ ⊢[PRAAx] le (fine F c G m d) s) :
    Γ ⊢[PRAAx] TerminalLatticeChart.labels (values F c G m r) (values F c G m s) m d := by
  unfold TerminalLatticeChart.labels
  ipra_enter [hi] with [hm,rank,hd,hr,hs]
  exact values_at _ _ _ _ _ _ _ _ hm rank hd hr hs hi

#print axioms size_at
#print axioms values_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
