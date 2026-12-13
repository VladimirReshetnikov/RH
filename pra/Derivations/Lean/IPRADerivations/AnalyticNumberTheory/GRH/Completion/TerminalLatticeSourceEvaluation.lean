import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceShared

/-! The variation of a polynomial on the fixed root disk controls
all later readings, including the scalar multiplying the class of
the corrected element. Only polynomial and scalar entries are used
to set the precision. -/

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

def accuracy (C H d : PTm n) := succ (variation C H (length C)) * d

ipra_subst accuracy

theorem accuracy_positive (C H d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (accuracy C H d) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) hd

theorem evaluation (C H d x y : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] bounded x H one) (hy : Γ ⊢[PRAAx] bounded y H one)
    (u : Γ ⊢[PRAAx] distanceBounded x y one (accuracy C H d)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C x) (evaluate C y) one d := by
  have h := accuracy_positive C H d hd
  have t := variation_prefix C H x y one _ (length C) hx hy h u (le_refl _)
  have j : Γ ⊢[PRAAx] le (accuracy C H d) (denominator C * accuracy C H d) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (denominator_positive _))
  exact distance_radius_mono _ _ _ _ _ _ h hd (by unfold accuracy; ipra_le sl (zero_le d))
    (distance_radius_mono_den h j t)

theorem at_label (F m C d r s i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le (accuracy C (radius F m) d) r)
    (hs : Γ ⊢[PRAAx] le (accuracy C (radius F m) d) s)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (entry (observed F m r) i))
      (evaluate C (entry (observed F m s) i)) one d := by
  have h := observed_labels F m _ r s hm rank (accuracy_positive _ _ _ hd) hr hs
  have a := (observed_data F m r hm rank).andE₂.andE₁
  have b := (observed_data F m s hm rank).andE₂.andE₁
  ipra_specialize a at i as x with [hi] using [images]
  ipra_specialize b at i as y with [hi] using [images]
  ipra_specialize h at i as u with [hi] using [TerminalLatticeChart.labels]
  exact evaluation _ _ _ _ _ hd x y u

#print axioms evaluation
#print axioms at_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
