import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationContinuity

/-! Uniform finite continuity of the even periodic Gaussian between
arbitrary nodes of the same fundamental interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPeriodizationIncrement

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierPeriodization (paired pairedBody paired_at rowData subst_rowData period gaussian_increment)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def incrementError (p c d P K u : PTm n) : PTm n :=
  K*(two*(num 16*c*K*u*unit p+num 14*d*P))

def incrementUnits (p d P : PTm n) : PTm n := d*P*unit p

ipra_subst incrementError [subst_unit]
ipra_subst incrementUnits [subst_unit]

private theorem weight_index (p P c d : PTm n) {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] weight p a P c d ≐ weight p b P c d := by
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl p, eq, .eqRefl P, .eqRefl c, .eqRefl d] using [subst_weight]

private theorem paired_increment (p c d P K k r u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] lt k K) (range : Γ ⊢[PRAAx] le (r+u) P) :
    Γ ⊢[PRAAx] distanceBounded (paired p c d P k (r+u)) (paired p c d P k r)
      (two*(num 16*c*K*u*unit p+num 14*d*P)) (incrementUnits p d P) := by
  let a := k*P+r
  let b := succ k*P
  let w := monus b (r+u)
  let E := num 16*c*K*u*unit p+num 14*d*P
  let D := incrementUnits p d P
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ hd hP) (unit_positive p)
  have span : Γ ⊢[PRAAx] b ≐ k*P+P := by unfold b; ipra_ring
  have top : Γ ⊢[PRAAx] le b (K*P) := mul_le_mul_right P hk
  have inside : Γ ⊢[PRAAx] le (r+u) b :=
    le_trans range (le_congr (.eqRefl _) span.eqSymm (le_add_left _ _))
  have leftTop : Γ ⊢[PRAAx] le (a+u) (K*P) :=
    le_trans (le_congr (by unfold a; ipra_ring) span.eqSymm (add_le_add_left (k*P) range)) top
  have sub := eq_add_of_le inside
  have prior := eq_add_of_le (le_trans (le_add_right r u) inside)
  have rightAt : Γ ⊢[PRAAx] monus b r ≐ w+u := by
    ipra_lc natEq sub-natEq prior
  have rightTop : Γ ⊢[PRAAx] le (w+u) (K*P) :=
    le_trans (le_congr rightAt (.eqRefl _) (GaussianMonicResidualRadius.monus_le_left b r)) top
  have leftAt : Γ ⊢[PRAAx] a+u ≐ k*P+(r+u) := by unfold a; ipra_ring
  have left := distance_congr (weight_index p P c d leftAt) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (gaussian_increment p a u P c d K hP hd leftTop)
  have right := distance_congr (.eqRefl _) (weight_index p P c d rightAt).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ E D hD (gaussian_increment p w u P c d K hP hd rightTop))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold E; ipra_ring) (.eqRefl _)
    (qsum_distance_add_same hD left right)

/-- A uniform rate for movement within any part of the fundamental
period, with no restriction that the starting node be the seam. -/
theorem period_increment (p c d P K r u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (range : Γ ⊢[PRAAx] le (r+u) P) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K (r+u)) (period p c d P K r)
      (incrementError p c d P K u) (incrementUnits p d P) := by
  let D := incrementUnits p d P
  let E := two*(num 16*c*K*u*unit p+num 14*d*P)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ hd hP) (unit_positive p)
  apply qsum_distance_bounded pairedBody pairedBody K (rowData p c d P (r+u)) (rowData p c d P r) E D hD
  ipra_enter [hk] with [hP, hd, range] using [Syn.shift, subst_rowData, E, D, subst_incrementUnits, subst_unit, PTm.subst_mul]
  let sh (t : PTm n) := Syn.shift t
  let k : PTm (n+1) := var 0
  exact distance_congr (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r+sh u)).eqSymm
    (paired_at (sh p) (sh c) (sh d) (sh P) k (sh r)).eqSymm (.eqRefl _) (.eqRefl _)
    (paired_increment (sh p) (sh c) (sh d) (sh P) (sh K) k (sh r) (sh u) hP hd hk range)

#print axioms period_increment

end LeanProofs.IPRA.Analysis.GaussianFourierPeriodizationIncrement
