import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairRefinement

/-! Fix the conjugation test before the scalar library, its size,
and the requested precision are given. The test consists of a
vanishing remainder and a single distance on a reference mesh
computed solely from the field and the proposed generator image. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point_distance)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open TerminalLatticeSource (radius anchor observed_labels accuracy at_label)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (F m : PTm n) := anchor F m + anchor F m + anchor F m

def calibration (F C m : PTm n) :=
  accuracy (coeffs C m) (radius F m) (threshold F m) + threshold F m

def certified (F C m i : PTm n) :=
  preserves F C m ⋏ conjugates F C m (calibration F C m) i (threshold F m)

def mesh (F C m D : PTm n) := calibration F C m + precisionForRoot F C m D

ipra_subst threshold [TerminalLatticeSource.subst_anchor]
ipra_subst calibration [subst_coeffs,subst_threshold,TerminalLatticeSource.subst_accuracy]
ipra_subst certified [subst_preserves,subst_conjugates,subst_calibration,subst_threshold]
ipra_subst mesh [subst_calibration,subst_precisionForRoot]

theorem at_later_mesh (F C m u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hu : Γ ⊢[PRAAx] le (calibration F C m) u)
    (check : Γ ⊢[PRAAx] conjugates F C m (calibration F C m) i (threshold F m)) :
    Γ ⊢[PRAAx] conjugates F C m u i (anchor F m) := by
  have hm := le_trans (Common.one_le_succ _) hi
  have hr : Γ ⊢[PRAAx] le one (anchor F m) := Common.one_le_succ _
  have ht : Γ ⊢[PRAAx] le one (threshold F m) := le_trans hr (le_add_left _ _)
  have cp := TerminalLatticeSource.at_label F m (coeffs C m) _ u (calibration F C m) i hm rank ht
    (le_trans (le_add_right _ _) hu) (le_add_right _ _) hi
  have a := observed_labels F m _ (calibration F C m) u hm rank ht (le_add_left _ _)
    (le_trans (le_add_left _ _) hu)
  ipra_specialize a at i as z with [hi] using [TerminalLatticeChart.labels]
  have b := distance_triangle_same _ _ _ _ _ _ ht (point_distance _ _ _ _ ht cp) check
  have c := distance_triangle_same _ _ _ _ _ _ ht b z
  have e : Γ ⊢[PRAAx] one*threshold F m ≐ (one+one+one)*anchor F m := by
    unfold threshold
    ipra_ring
  exact distance_radius_mono _ _ _ _ _ _ ht hr (le_congr e (.eqRefl _) (le_refl _)) c

theorem arbitrary_precision (F C m u i D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (h : Γ ⊢[PRAAx] certified F C m i) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (mesh F C m D) u) :
    Γ ⊢[PRAAx] conjugates F C m u i D :=
  refine_test _ _ _ _ _ _ hi rank h.andE₁ hd (le_trans (le_add_left _ _) hu)
    (at_later_mesh _ _ _ _ _ hi rank (le_trans (le_add_right _ _) hu) h.andE₂)

#print axioms at_later_mesh
#print axioms arbitrary_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
