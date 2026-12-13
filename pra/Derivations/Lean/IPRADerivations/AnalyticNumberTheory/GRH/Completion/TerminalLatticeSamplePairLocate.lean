import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCandidateCost

/-! Match the candidate images with a common list of solver samples.
Separation of the images forces a permutation. Its inverse finds
an endomorphism whose conjugated value is near the chosen root. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalProductWitness (selected_range selected_distance)
open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorReadback (value)
open TerminalLatticeSource (resolution points small radius_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def depth (F L m R : PTm n) := resolution m (disk F L m) R
def targets (F L m R : PTm n) := points F m (depth F L m R)
def images (F L m u i : PTm n) := candidates L m (root F m u i)
def slot (F L m R u i : PTm n) :=
  index (images F L m u i) (targets F L m R) m R (root F m u i)

ipra_subst depth [TerminalLatticeSource.subst_resolution,subst_disk]
ipra_subst targets [TerminalLatticeSource.subst_points,subst_depth]
ipra_subst images [subst_candidates,subst_root]
ipra_subst slot [subst_index,subst_images,subst_targets,subst_root]

theorem assignment (F L m R u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hL : Γ ⊢[PRAAx] length L ≐ m) (h : Γ ⊢[PRAAx] endomorphisms F L m)
    (hr : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (survey F L m (depth F L m R)) u) :
    Γ ⊢[PRAAx] TerminalGeneratorProduct.paired (images F L m u i) (targets F L m R) m R := by
  have hm := le_trans (Common.one_le_succ _) hi
  have hh : Γ ⊢[PRAAx] le one (disk F L m) := le_trans (radius_one _ _) (le_add_right _ _)
  unfold TerminalGeneratorProduct.paired
  ipra_enter [hj] with [hi,rank,hL,h,hr,hu,hm,hh] using [TerminalGeneratorProduct.subst_pairedAt,
    subst_depth,subst_targets,subst_images,subst_survey,subst_endomorphisms,subst_disk,TerminalEulerRank.subst_test]
  ipra_scope j sh Δ shifting [F,L,m,u,i,R]
  have a := candidate_bound F' L' m' u' i' j hi rank hL hj
  have b := candidate_residual F' L' m' (depth F' L' m' R') u' i' j hi rank h (Common.one_le_succ _) hu hj
  have t := TerminalLatticeSource.small F' m' (disk F' L' m') R' (depth F' L' m' R')
    (entry (images F' L' m' u' i') j) hm hh hr (le_refl _) a b
  exact .andI (selected_range _ _ _ _ _ hm hr t) (selected_distance _ _ _ _ _ hm hr t)

theorem locate (F L m Q R u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hL : Γ ⊢[PRAAx] length L ≐ m) (h : Γ ⊢[PRAAx] endomorphisms F L m)
    (hq : Γ ⊢[PRAAx] le one Q) (late : Γ ⊢[PRAAx] lt (two*Q) R)
    (hu : Γ ⊢[PRAAx] le (survey F L m (depth F L m R)) u)
    (sep : Γ ⊢[PRAAx] separation (images F L m u i) Q) :
    let j := slot F L m R u i
    let z := root F m u i
    Γ ⊢[PRAAx] lt j m ⋏ distanceBounded (point (value (entry L j) m z)) z (one+one) R := by
  intro j z
  have hm := le_trans (Common.one_le_succ _) hi
  have hr := le_trans (Common.one_le_succ _) late
  have hh : Γ ⊢[PRAAx] le one (disk F L m) := le_trans (radius_one _ _) (le_add_right _ _)
  have p := assignment F L m R u i hi rank hL h hr hu
  have a := root_bounds F m u i (depth F L m R) hi rank (Common.one_le_succ _)
    (le_trans (le_add_right _ _) hu)
  have w := TerminalLatticeSource.small F m (disk F L m) R (depth F L m R) z hm hh hr (le_refl _)
    (bounded_radius_mono_one (le_add_right _ _) a.andE₁) a.andE₂
  have v := inverse (images F L m u i) (targets F L m R) m Q R z (sequence_length _ _ _) hq sep late p
    (selected_range _ _ _ _ _ hm hr w) (selected_distance _ _ _ _ _ hm hr w)
  have hj : Γ ⊢[PRAAx] lt j m := v.andE₁
  exact .andI hj (distance_congr (candidate L m z j hj) (.eqRefl _) (.eqRefl _) (.eqRefl _) v.andE₂)

#print axioms assignment
#print axioms locate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
