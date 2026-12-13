import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCalibration

/-! A matching observation may be made on any sufficiently fine
mesh. This allows all candidate images to be tested simultaneously,
before one of them is selected. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point_distance)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open TerminalLatticeSource (radius anchor observed_labels)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def witness (F C m i v : PTm n) :=
  preserves F C m ⋏ le (calibration F C m) v ⋏ conjugates F C m v i (threshold F m)

ipra_subst witness [subst_preserves,subst_conjugates,subst_calibration,subst_threshold]

theorem from_observation (F C m u i D v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] witness F C m i v) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (mesh F C m D) u) :
    Γ ⊢[PRAAx] conjugates F C m u i D := by
  have hm := le_trans (Common.one_le_succ _) hi
  have hr : Γ ⊢[PRAAx] le one (anchor F m) := Common.one_le_succ _
  have ht : Γ ⊢[PRAAx] le one (threshold F m) := le_trans hr (le_add_left _ _)
  have a : Γ ⊢[PRAAx] le (calibration F C m) u := le_trans (le_add_right _ _) hu
  have b := h.andE₂.andE₁
  have cp := TerminalLatticeSource.at_label F m (coeffs C m) _ u v i hm rank ht
    (le_trans (le_add_right _ _) a) (le_trans (le_add_right _ _) b) hi
  have c := observed_labels F m _ v u hm rank ht (le_trans (le_add_left _ _) b)
    (le_trans (le_add_left _ _) a)
  ipra_specialize c at i as z with [hi] using [TerminalLatticeChart.labels]
  have t := distance_triangle_same _ _ _ _ _ _ ht (point_distance _ _ _ _ ht cp) h.andE₂.andE₂
  have d := distance_triangle_same _ _ _ _ _ _ ht t z
  have e : Γ ⊢[PRAAx] one*threshold F m ≐ (one+one+one)*anchor F m := by
    unfold threshold
    ipra_ring
  exact refine_test _ _ _ _ _ _ hi rank h.andE₁ hd (le_trans (le_add_left _ _) hu)
    (distance_radius_mono _ _ _ _ _ _ ht hr (le_congr e (.eqRefl _) (le_refl _)) d)

#print axioms from_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
