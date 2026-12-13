import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceConsistency

/-! Two approximate roots lying within the fixed separation
threshold refine to the same root. Select witnesses in one
common solver list and compare their actual indices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den distance_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalProductWitness (selected_range selected_distance)
open GaussianRationalSeparatedDeflation (separation)
open TerminalEulerQuotient (original)
open TerminalLatticeSource (points resolution clock count gap gap_positive distinct anchor small)
open private nearby from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceConsistency

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_slot (A m Q R D j k x y : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation A Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (deep : Γ ⊢[PRAAx] le R D)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m)
    (a : Γ ⊢[PRAAx] distanceBounded x (entry A j) one D)
    (b : Γ ⊢[PRAAx] distanceBounded y (entry A k) one D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one R) :
    Γ ⊢[PRAAx] distanceBounded x y (one+one) D := by
  have hr := le_trans (Common.one_le_succ _) late
  have hd := le_trans hr deep
  have c := distance_triangle_same _ _ _ _ _ _ hr
    (distance_symmetric _ _ _ _ hr (distance_radius_mono_den hr deep a)) near
  have u := distance_triangle_same _ _ _ _ _ _ hr c (distance_radius_mono_den hr deep b)
  have eq := le_antisymm (nearby _ _ _ _ _ _ ha hq hr sep late hj u)
    (nearby _ _ _ _ _ _ ha hq hr sep late hk (distance_symmetric _ _ _ _ hr u))
  exact distance_triangle_same _ _ _ _ _ _ hd
    (distance_congr (.eqRefl _) (entry_congr (.eqRefl _) eq) (.eqRefl _) (.eqRefl _) a)
    (distance_symmetric _ _ _ _ hd b)

def testDepth (F m H D : PTm n) := resolution m H (anchor F m + (D+D))

ipra_subst testDepth [TerminalLatticeSource.subst_resolution,TerminalLatticeSource.subst_anchor]

theorem isolate (F m H D x y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (bx : Γ ⊢[PRAAx] bounded x H one) (by' : Γ ⊢[PRAAx] bounded y H one)
    (rx : Γ ⊢[PRAAx] bounded (evaluate (original F m) x) one (testDepth F m H D))
    (ry : Γ ⊢[PRAAx] bounded (evaluate (original F m) y) one (testDepth F m H D))
    (near : Γ ⊢[PRAAx] distanceBounded x y one (anchor F m)) :
    Γ ⊢[PRAAx] distanceBounded x y one D := by
  let R := anchor F m + (D+D)
  let T := testDepth F m H D
  let S := clock F m T + T
  have hs : Γ ⊢[PRAAx] le T S := le_add_left _ _
  have hr : Γ ⊢[PRAAx] le one R := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have px := small F m H R S x hm hh hr hs bx rx
  have py := small F m H R S y hm hh hr hs by' ry
  have sep := distinct F m S hm rank (le_trans (Common.one_le_succ _) hs)
    (le_trans (le_trans (le_add_right _ _) (le_succ_self _)) (le_add_right _ _))
  have b := same_slot _ _ _ _ R _ _ _ _ (count F m S) (gap_positive _ _) sep (le_refl _)
    (le_add_right _ _) (selected_range _ _ _ _ _ hm hr px) (selected_range _ _ _ _ _ hm hr py)
    (selected_distance _ _ _ _ _ hm hr px) (selected_distance _ _ _ _ _ hm hr py) near
  exact distance_radius_mono _ _ _ _ _ _ hr hd (by unfold R; ipra_le sl (zero_le (anchor F m))) b

#print axioms same_slot
#print axioms isolate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
