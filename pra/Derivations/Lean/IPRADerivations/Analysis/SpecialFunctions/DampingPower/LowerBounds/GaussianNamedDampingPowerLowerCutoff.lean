import IPRADerivations.Analysis.SpecialFunctions.DampingPower.LowerBounds.GaussianNamedDampingPowerLowerCutoffSource
import IPRADerivations.Analysis.SpecialFunctions.DampingPower.LowerBounds.GaussianNamedDampingPowerLowerFinite
import IPRADerivations.Analysis.Integration.CompactGrids.Splits.GaussianCompactAlignedSplit
import IPRADerivations.Analysis.Integration.CompactGrids.Splits.GaussianCompactZeroWidth
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# Actual named damping lower-cutoff convergence

The ordinary affine quadrature is compared with the existing cofinal
root subdivisions. The exact endpoint norm bounds apply uniformly to
all positive named damping parameters. The final estimate retains the
requested compact observation clock.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedDampingPowerLowerCutoff

open_ipra
open GaussianNamedDampingPowerLowerCutoffSource (source compact_source rescaled_modulus right_bound)
open GaussianNamedDampingPowerCompact (evaluatorF fixedData nameF data lipschitz compact_input)
open GaussianGammaIntegralCutoffs (height etaDen top)
open GaussianGammaCompactCutoffGeometry (lowerWidth)
open GaussianEulerLowerTailPartition (totalWidth)
open GaussianEulerLowerCofinalQuadrature (rootMesh transformed)
open GaussianCompactRiemannName (precision)
open GaussianNamedDampingPowerLowerFinite (rightBody rightEndpoints originalQuadrature original_native_lower_tail_bound)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalSlackRemoval (slack slack_removal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (F G : PR 2) (s z Rz B A x y C R p q : PTm n) : PTm n :=
  ap2 (nameF F G) s (data z Rz B x y C R one (lowerWidth p q A) (etaDen q A Rz) (top q A Rz))
def radius (s p A Rz : PTm n) : PTm n := A*unit s+unit (height p A Rz)
def denominator (s p A Rz : PTm n) : PTm n := unit (height p A Rz)*unit s

@[simp] private theorem subst_point {m : ℕ} (σ : Fin n → PTm m) (F G : PR 2) (s z Rz B A x y C R p q : PTm n) :
    Syn.subst σ (point F G s z Rz B A x y C R p q) =
      point F G (Syn.subst σ s) (Syn.subst σ z) (Syn.subst σ Rz) (Syn.subst σ B) (Syn.subst σ A)
        (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ C) (Syn.subst σ R) (Syn.subst σ p) (Syn.subst σ q) := by
  simp [point,etaDen,top,height,GaussianGammaIntegralCutoffs.tailCoefficient,one]
@[simp] private theorem subst_radius {m : ℕ} (σ : Fin n → PTm m) (s p A Rz : PTm n) :
    Syn.subst σ (radius s p A Rz) = radius (Syn.subst σ s) (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ Rz) := by
  simp [radius,height,GaussianGammaIntegralCutoffs.tailCoefficient]
@[simp] private theorem subst_denominator {m : ℕ} (σ : Fin n → PTm m) (s p A Rz : PTm n) :
    Syn.subst σ (denominator s p A Rz) = denominator (Syn.subst σ s) (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ Rz) := by
  simp [denominator,height,GaussianGammaIntegralCutoffs.tailCoefficient]

private theorem rights (F G : PR 2) (s N p q k z Rz B x y C₀ C R₀ R : PTm n)
    (hs : Γ ⊢[PRAAx] source F G z Rz B (succ k) x y C₀ C R₀ R)
    (hN : Γ ⊢[PRAAx] le one N) (hpq : Γ ⊢[PRAAx] le p q) : Γ ⊢[PRAAx]
    rightEndpoints (evaluatorF F G) s N p q k Rz (fixedData z B x y) := by
  unfold rightEndpoints
  ipra_enter [hi] with [hs, hN, hpq]
  simpa only [GaussianNamedDampingPowerLowerFinite.subst_rightBody,GaussianNamedDampingPowerCompact.subst_fixedData,
    Syn.shift,rightBody] using right_bound F G (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hN hpq hi

private theorem native_bound (F G : PR 2) (t z Rz B k x y C₀ C R₀ R p q : PTm n)
    (hs : Γ ⊢[PRAAx] source F G z Rz B (succ k) x y C₀ C R₀ R) (hpq : Γ ⊢[PRAAx] lt p q) :
    let A := succ k
    let E := etaDen q A Rz
    let T := top q A Rz
    let L := lipschitz Rz C R E T
    Γ ⊢[PRAAx] bounded (transformed (evaluatorF F G) t A (lowerWidth p q A) E L T (fixedData z B x y))
      (GaussianEulerLowerTailFiniteBudget.numerator t p q k Rz L) (GaussianEulerLowerTailFiniteBudget.denominator t p k Rz) := by
  dsimp only
  let E := etaDen q (succ k) Rz
  let T := top q (succ k) Rz
  let L := lipschitz Rz C R E T
  let N := rootMesh t L T
  let s := precision t T
  have hn := GaussianEulerLowerCofinalQuadrature.root_mesh_positive (Γ := Γ) t L T
  have width := GaussianEulerLowerTailRootGrid.time_width (Γ := Γ) N p q (succ k)
  have hw : Γ ⊢[PRAAx] le one (totalWidth N p q (succ k)) := le_congr (.eqRefl _) width.eqSymm
    (positive_product _ _ (GaussianGammaCompactCutoffGeometry.lower_positive p q (succ k) hs.andE₁.andE₂.andE₁ hpq)
      (GaussianPolynomialPerturbation.power_positive N (succ k) hn))
  have src : Γ ⊢[PRAAx] GaussianNamedDampingPowerLowerFinite.source (evaluatorF F G) s N p q k Rz L (fixedData z B x y) :=
    .andI hn (.andI (le_of_lt hpq) (.andI hw (.andI
      (rescaled_modulus F G N p q k z Rz B x y C₀ C R₀ R hs hn (le_of_lt hpq))
      (rights F G s N p q k z Rz B x y C₀ C R₀ R hs hn (le_of_lt hpq)))))
  have hp : Γ ⊢[PRAAx] le (unit t) N := by
    unfold N rootMesh; ipra_le! with [GaussianCompactRiemannName.mesh_positive (Γ := Γ) t L T]
  have later : Γ ⊢[PRAAx] le (unit t) (unit s) :=
    GaussianExponentialReference.unit_monotone (le_trans (le_add_right t T) (le_add_right _ _))
  have eq : Γ ⊢[PRAAx] originalQuadrature (evaluatorF F G) s N p q k Rz (fixedData z B x y) ≐
      transformed (evaluatorF F G) t (succ k) (lowerWidth p q (succ k)) E L T (fixedData z B x y) :=
    GaussianCompactAlignedSplit.quadrature_congr (evaluatorF F G) (.eqRefl _) width
      (GaussianEulerLowerTailRootGrid.time_first N p q (succ k)) width
      (GaussianEulerLowerTailRootGrid.time_denominator N q (succ k) Rz) (.eqRefl _)
  ipra_bound_congr (original_native_lower_tail_bound (evaluatorF F G) s t N p q k Rz L (fixedData z B x y) src hp later) with [eq]

theorem original_strict_bound (F G : PR 2) (s z Rz B k x y C₀ C R₀ R p q : PTm n)
    (hs : Γ ⊢[PRAAx] source F G z Rz B (succ k) x y C₀ C R₀ R) (hpq : Γ ⊢[PRAAx] lt p q) : Γ ⊢[PRAAx]
    bounded (point F G s z Rz B (succ k) x y C R p q) (radius s p (succ k) Rz) (denominator s p (succ k) Rz) := by
  let A := succ k
  let E := etaDen q A Rz
  let W := lowerWidth p q A
  let T := top q A Rz
  let L := lipschitz Rz C R E T
  let X := fixedData z B x y
  let J := evaluatorF F G
  let K := GaussianEulerLowerTailFiniteBudget.residual (GaussianEulerLowerTailFiniteBudget.scale p q k) L
  let t := GaussianRationalSlackRemoval.precision (point F G s z Rz B A x y C R p q) (radius s p A Rz) (denominator s p A Rz) (K+two)
  have hA : Γ ⊢[PRAAx] le one A := hs.andE₁.andE₂.andE₁
  have near := GaussianEulerLowerCofinalQuadrature.observations J t s A W E L T X
    (.andI hA (.andI (GaussianGammaCompactCutoffGeometry.lower_positive p q A hA hpq)
      (compact_input F G z Rz B x y C₀ C R₀ R one W E T (compact_source F G z Rz B A x y C₀ C R₀ R p q hs (le_of_lt hpq)))))
  have corr := distance_congr (.eqRefl _) (GaussianCompactRiemannName.name_at (Γ := Γ) J s one W E L T X).eqSymm (.eqRefl _) (.eqRefl _) near
  exact slack_removal_at _ _ _ _ (positive_product _ _ (unit_positive _) (unit_positive s))
    (GaussianEulerNamedLowerTail.compared_bound_to_slack _ _ A (unit (height p A Rz)) K s t (unit_positive (height p A Rz))
      (distance_symmetric _ _ _ _ (positive_product (Γ := Γ) _ _ (unit_positive t) (unit_positive s)) corr)
      (native_bound F G t z Rz B k x y C₀ C R₀ R p q hs hpq))

private theorem coincident_bound (F G : PR 2) (s z Rz B A x y C R p q : PTm n) (eq : Γ ⊢[PRAAx] p ≐ q) :
    Γ ⊢[PRAAx] bounded (point F G s z Rz B A x y C R p q) (radius s p A Rz) (denominator s p A Rz) := by
  let E := etaDen q A Rz
  let T := top q A Rz
  let L := lipschitz Rz C R E T
  let X := fixedData z B x y
  let J := evaluatorF F G
  have width : Γ ⊢[PRAAx] lowerWidth p q A ≐ lowerWidth p p A := by
    ipra_congr (lowerWidth (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, eq.eqSymm, .eqRefl A]
  have hz := width.eqTrans (GaussianGammaCompactCutoffGeometry.same_lower p A)
  have e : Γ ⊢[PRAAx] point F G s z Rz B A x y C R p q ≐ qzero := by
    change Γ ⊢[PRAAx] ap2 (GaussianCompactRiemannName.nameF J) s
      (GaussianCompactRiemannName.data one (lowerWidth p q A) E L T X) ≐ qzero
    ipra_transport (GaussianCompactZeroWidth.observation_zero (Γ := Γ) J s one E L T X
      (GaussianGammaIntegralCutoffs.eta_den_positive q A Rz)) with [hz.eqSymm]
  ipra_bound_congr (GaussianEulerNamedUpperTail.zero_bound (radius s p A Rz) (denominator s p A Rz)
    (positive_product _ _ (unit_positive _) (unit_positive s))) with [e]

theorem original_bound (F G : PR 2) (s z Rz B A x y C₀ C R₀ R p q : PTm n)
    (hs : Γ ⊢[PRAAx] source F G z Rz B A x y C₀ C R₀ R) (hpq : Γ ⊢[PRAAx] le p q) : Γ ⊢[PRAAx]
    bounded (point F G s z Rz B A x y C R p q) (radius s p A Rz) (denominator s p A Rz) := by
  refine .orE (lt_or_eq_of_le hpq) ?_ (coincident_bound F G s z Rz B A x y C R p q Prf.hyp0)
  ipra_branch hlt with [hs]
  let k := LeanProofs.IPRA.PTm.monus A one
  have e := GaussianCompactRiemannName.positive_as_successor A hs.andE₁.andE₂.andE₁
  have hs' : lt p q :: Γ ⊢[PRAAx] source F G z Rz B (succ k) x y C₀ C R₀ R := by ipra_transport hs with [e]
  ipra_transport (original_strict_bound F G s z Rz B k x y C₀ C R₀ R p q hs' hlt) with [e.eqSymm]

theorem actual_named_lower_cutoff_observations_bounded_closed (F G : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
      (source F G (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) ⟶
        le (var 11) (var 12) ⟶
        bounded (point F G (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 8) (var 10) (var 11) (var 12))
          (radius (var 0) (var 11) (var 4) (var 2)) (denominator (var 0) (var 11) (var 4) (var 2))) :=
  closeUniv 13 (.impI (.impI (original_bound F G _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianNamedDampingPowerLowerCutoff
