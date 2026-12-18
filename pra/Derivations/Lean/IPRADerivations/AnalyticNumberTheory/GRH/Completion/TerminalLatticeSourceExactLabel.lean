import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianSeparatedLabels
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEvaluation

/-! Label an exact Gaussian rational root on the fixed reference grid.
The separation estimate identifies the same label on every finer
grid. In particular, the choice is independent of the scalar list,
the sampling mesh and the accuracy requested later. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono_den distance_congr)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalProductWitness (selected selected_range selected_distance subst_selected)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSeparatedDeflation (refine_label)
open MetricTactics (bounded_of_distance_zero distance_refl)
open TerminalEulerQuotient (original)
open TerminalGeneratorProduct (paired)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m x D R S : PTm n}

def exactLabel (F m x : PTm n) := selected (reference F m) m x one (anchor F m)

ipra_subst exactLabel [subst_selected,subst_reference,subst_anchor]

theorem clock_covers (F m D : PTm n) : Γ ⊢[PRAAx] le D (clock F m D) := by
  have pos : Γ ⊢[PRAAx] le one (cost F m) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ _)
      (pw_one_le (radius_one F m) m)) (le_refl one)
  exact le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D pos))
    (le_trans (le_add_left _ _) (le_succ_self _))

theorem selected_root (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] le (budget F m R) S) (hx : Γ ⊢[PRAAx] bounded x (radius F m) one)
    (root : Γ ⊢[PRAAx] evaluate (original F m) x ≐ qzero) :
    let P := points F m S
    let i := selected P m x one R
    Γ ⊢[PRAAx] lt i m ⋏ distanceBounded x (entry P i) one R := by
  have hb : Γ ⊢[PRAAx] le one (budget F m R) := Common.one_le_succ _
  have r := small F m _ R S x hm (radius_one F m) hr hs hx
    (bound_congr root.eqSymm (.eqRefl _) (.eqRefl _) (bounded_of_distance_zero hb (distance_refl hb)))
  exact .andI (selected_range _ _ _ _ _ hm hr r) (selected_distance _ _ _ _ _ hm hr r)

theorem exact_label (hm : Γ ⊢[PRAAx] le one m) (hx : Γ ⊢[PRAAx] bounded x (radius F m) one)
    (root : Γ ⊢[PRAAx] evaluate (original F m) x ≐ qzero) :
    Γ ⊢[PRAAx] lt (exactLabel F m x) m ⋏
      distanceBounded x (entry (reference F m) (exactLabel F m x)) one (anchor F m) :=
  selected_root hm (Common.one_le_succ _) (clock_covers _ _ _) hx root

theorem exact_observed (u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hx : Γ ⊢[PRAAx] bounded x (radius F m) one)
    (root : Γ ⊢[PRAAx] evaluate (original F m) x ≐ qzero) :
    Γ ⊢[PRAAx] distanceBounded x (entry (observed F m u) (exactLabel F m x)) one (anchor F m+u) := by
  let R := anchor F m
  let S := shared F m u
  let i := exactLabel F m x
  have hr : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hs : Γ ⊢[PRAAx] le (budget F m (R+u)) S := le_trans (le_add_left _ _) (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le (threshold F m) S :=
    le_trans (le_trans (le_add_right _ _) (le_succ_self _))
      (le_trans (le_add_right _ _) (le_add_right _ _))
  have sep := distinct F m S hm rank (le_trans (Common.one_le_succ _) hs) ht
  have fine := selected_root hm (le_trans hr (le_add_right _ _)) hs hx root
  have a := exact_label hm hx root
  have p := (labels F m S hm rank
    (le_trans (budget_mono _ _ _ _ (le_add_right R u)) hs)).andE₁
  ipra_specialize p at i as b with [a.andE₁] using [paired]
  have t := refine_label (count F m S) (gap_positive F m) sep (le_refl R)
    (le_add_right R u) b.andE₁ fine.andE₁ (distance_symmetric _ _ _ _ hr a.andE₂)
    b.andE₂ fine.andE₂
  exact distance_congr (.eqRefl _) (table_at F m S i a.andE₁).eqSymm (.eqRefl _) (.eqRefl _) t

theorem exact_value (C u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hx : Γ ⊢[PRAAx] bounded x (radius F m) one)
    (root : Γ ⊢[PRAAx] evaluate (original F m) x ≐ qzero)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (accuracy C (radius F m) D) u) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (entry (observed F m u) (exactLabel F m x)))
      (evaluate C x) one D := by
  have p := (observed_data F m u hm rank).andE₂.andE₁
  ipra_specialize p at (exactLabel F m x) as b with [(exact_label hm hx root).andE₁] using [images]
  have ha := accuracy_positive C (radius F m) D hd
  exact evaluation C _ _ _ _ hd b hx (distance_symmetric _ _ _ _ ha
    (distance_radius_mono_den ha (le_trans hu (le_add_left _ _)) (exact_observed u hm rank hx root)))

#print axioms exact_label
#print axioms exact_observed
#print axioms exact_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
