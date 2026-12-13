import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeIdentification
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiTransitionName

/-! The native holomorphic value charts glue by one named exponential
on their common band. The transition is independent of the point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast multiply_equivalent product_distance)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_symm cross_trans cross_refl)
open GaussianNameRingLaws (equivalent_of_envelope multiply_sample_error multiply_associative)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeNormalized (gaugeCap gauge_bound)
open TerminalVacuumJacobiGaugeSamples (gauge denominator_positive)
open TerminalVacuumJacobiGaugeTransition (radialGap transition gauge_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev tF : PR 2 := TerminalVacuumJacobiTransitionName.nameF
abbrev gF : PR 2 := TerminalVacuumJacobiGaugeName.nameF
abbrev jF : PR 2 := TerminalVacuumJacobiPointName.nameF
abbrev cF : PR 2 := TerminalVacuumJacobiGaugeValueName.nameF
abbrev tData (N d H J : PTm n) := TerminalVacuumJacobiTransitionName.nameData N d H J
abbrev gData (N d H : PTm n) (a b : ZT n) := TerminalVacuumJacobiGaugeName.nameData N d H a b
abbrev jData (N d : PTm n) (a b : ZT n) := TerminalVacuumJacobiPointName.data N d a b
abbrev cData (N d H : PTm n) (a b : ZT n) := TerminalVacuumJacobiGaugeValueName.data N d H a b

private def budget (N d H J : PTm n) (a b : ZT n) :=
  (multiplyModulus tF gF (tData N d H J) (gData N d H a b)+one)+
    (TerminalVacuumJacobiTransitionName.budget d (radialGap H J)*gaugeCap+two*TerminalVacuumJacobiGaugeName.budget d H)+
    TerminalVacuumJacobiGaugeTransition.budget+TerminalVacuumJacobiGaugeName.budget d J

ipra_subst budget [tData,gData,gaugeCap,pw]

private theorem bounded_transition (N d H J k : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] bounded (ap2 tF k (tData N d H J)) two one := by
  let v := TerminalVacuumJacobiTransitionName.snapshot d H J k
  have hD := denominator_positive N (denominator v) hN (coefficient_range d v hd).andE₁
  exact bound_congr (TerminalVacuumJacobiTransitionName.name_at N d H J k).eqSymm (.eqRefl _) (.eqRefl _)
    (observation_bound v _ _ hD)

private theorem gauge_at (N d H J k : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (multiplyF tF gF) k (multiplyData tF gF (tData N d H J) (gData N d H a b)))
      (ap2 gF k (gData N d J a b)) (budget N d H J a b) (unit k) := by
  let p := phasePrecisionFloor k
  let e := denominator k
  let c := numerator d k
  let T := transition k N c e H J
  let G := gauge p k N c e H a b
  let Y := gauge p k N c e J a b
  let A := TerminalVacuumJacobiTransitionName.budget d (radialGap H J)
  let B := TerminalVacuumJacobiGaugeName.budget d H
  let E := unit k
  have hE := unit_positive (Γ := Γ) k
  have he := (coefficient_range d k hd).andE₁
  have ht := TerminalVacuumJacobiTransitionName.against_name k k N d H J k k hN hd (le_refl k) (le_refl k) (le_refl k)
  have near (L : PTm n) := TerminalVacuumJacobiGaugeName.against_name p k k N d L k k a b hN hd
    (le_refl k) (le_refl k) (le_refl p) (le_refl k)
  have compare := product_distance T _ G _ A B E gaugeCap two hE ht (near H)
    (gauge_bound p k N c e H a b hN he) (bounded_transition N d H J k hN hd)
  have stage := multiply_sample_error tF gF (tData N d H J) (gData N d H a b) k
    (TerminalVacuumJacobiTransitionName.point_name N d H J hN hd) (TerminalVacuumJacobiGaugeName.point_name N d H a b hN hd)
  have small := distance_triangle_same _ _ _ _ _ E hE stage (distance_symmetric _ _ _ _ hE compare)
  have mid := distance_triangle_same _ _ Y _ _ E hE small (gauge_overlap p k N c e H J a b hN he hb h)
  exact distance_triangle_same _ _ _ _ _ E hE mid (near J)

/-- The native gauge names on any two nested bands differ by exactly
the native radial transition. -/
theorem named_gauge_overlap (N d H J : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF tF gF) gF
      (multiplyData tF gF (tData N d H J) (gData N d H a b)) (gData N d J a b) := by
  have ht := TerminalVacuumJacobiTransitionName.point_name N d H J hN hd
  have hG (L : PTm n) := TerminalVacuumJacobiGaugeName.point_name N d L a b hN hd
  refine equivalent_of_envelope _ _ _ _ (budget N d H J a b) (multiply_fast _ _ _ _ ht (hG H)) (hG J) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd,hb,h] using [subst_budget,tData,gData]
  ipra_scope k sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact gauge_at (sh N) (sh d) (sh H) (sh J) k (w a) (w b) hN hd hb h

/-- Independent observations of the smaller chart multiplied by the
point-independent transition give the larger chart's named value. -/
theorem named_chart_overlap (N d H J : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] le (zabs b) H) (h : Γ ⊢[PRAAx] le H J) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF tF cF) cF
      (multiplyData tF cF (tData N d H J) (cData N d H a b)) (cData N d J a b) := by
  let x := tData N d H J
  let y := gData N d H a b
  let y' := gData N d J a b
  let z := jData N d a b
  let C := cData N d H a b
  let U := multiplyData gF jF y z
  let U' := multiplyData gF jF y' z
  let V := multiplyData tF gF x y
  have xt := TerminalVacuumJacobiTransitionName.point_name N d H J hN hd
  have yt := TerminalVacuumJacobiGaugeName.point_name N d H a b hN hd
  have yt' := TerminalVacuumJacobiGaugeName.point_name N d J a b hN hd
  have zt := TerminalVacuumJacobiPointName.point_name N d a b hN hd
  have Ct := TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd
  have small : Γ ⊢[PRAAx] crossEquivalent (multiplyF gF jF) cF U C :=
    TerminalVacuumJacobiGaugeIdentification.named_equivalence N d H a b hN hd
  have big : Γ ⊢[PRAAx] crossEquivalent (multiplyF gF jF) cF U' (cData N d J a b) :=
    TerminalVacuumJacobiGaugeIdentification.named_equivalence N d J a b hN hd
  have enter := multiply_equivalent tF tF cF (multiplyF gF jF) x x C U xt xt Ct (multiply_fast _ _ _ _ yt zt)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ xt))
    (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ small))
  have assoc := cross_symm _ _ _ _ (multiply_associative tF gF jF x y z xt yt zt)
  have move := multiply_equivalent (multiplyF tF gF) gF jF jF V y' z z
    (multiply_fast _ _ _ _ xt yt) yt' zt zt
    (cross_to_diagonal _ _ _ _ (named_gauge_overlap N d H J a b hN hd hb h))
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ zt))
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ enter assoc) move) big

#print axioms named_gauge_overlap
#print axioms named_chart_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartOverlap
