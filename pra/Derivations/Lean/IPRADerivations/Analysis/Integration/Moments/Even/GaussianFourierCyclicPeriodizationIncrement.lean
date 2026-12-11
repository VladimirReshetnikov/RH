import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationIncrement
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.FiniteSetExponential

/-! The finite Gaussian period has the same local rate across the
cyclic seam. Both orientations of the discrete step are explicit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierCyclicPeriodizationIncrement

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPeriodization (period subst_period)
open GaussianFourierPeriodizationContinuity (period_reflect)
open GaussianFourierPeriodizationIncrement (incrementError incrementUnits period_increment)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem period_index (p c d P K : PTm n) {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] period p c d P K a ≐ period p c d P K b := by
  ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, .eqRefl c, .eqRefl d, .eqRefl P, .eqRefl K, eq] using [subst_period]

private theorem increment_units_positive (p d P : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (incrementUnits p d P) := positive_product _ _ (positive_product _ _ hd hP) (unit_positive p)

private theorem period_distance_ordered (p c d P K a b u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (bound : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le a b) (gap : Γ ⊢[PRAAx] le b (a+u)) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K b) (period p c d P K a)
      (incrementError p c d P K u) (incrementUnits p d P) := by
  let v := monus b a
  have read := eq_add_of_le ordered
  have small : Γ ⊢[PRAAx] le v u := Order.monus_le_of_le_add gap
  have near := period_increment p c d P K a v hP hd (le_congr read (.eqRefl _) bound)
  have room : Γ ⊢[PRAAx] le (incrementError p c d P K v) (incrementError p c d P K u) := by
    unfold incrementError
    ipra_le 32*𝔞 c*(𝔞 K)^2*𝔞 (unit p)*sl small
  exact distance_radius_mono_same (increment_units_positive p d P hP hd) room
    (distance_congr (period_index p c d P K read).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near)

private theorem period_distance (p c d P K a b u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] le a P) (hb : Γ ⊢[PRAAx] le b P)
    (left : Γ ⊢[PRAAx] le b (a+u)) (right : Γ ⊢[PRAAx] le a (b+u)) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K b) (period p c d P K a)
      (incrementError p c d P K u) (incrementUnits p d P) := by
  ipra_rcases le_total a b as forward | backward with [hP, hd, ha, hb, left, right]
  · exact period_distance_ordered p c d P K a b u hP hd hb forward left
  · exact distance_symmetric _ _ _ _ (increment_units_positive p d P hP hd)
      (period_distance_ordered p c d P K b a u hP hd ha backward right)

/-- Moving by u in the forward cyclic direction pays the same rate
as a step of length u inside the fundamental interval. -/
theorem cyclic_increment (p c d P K r u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] lt r P) (hu : Γ ⊢[PRAAx] le u P) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K (rem (r+u) P)) (period p c d P K r)
      (incrementError p c d P K u) (incrementUnits p d P) := by
  ipra_rcases lt_or_le (r+u) P as direct | wrap with [hP, hd, hr, hu]
  · have read := rem_of_lt (Common.pos_of_one_le hP) direct
    exact distance_congr (period_index p c d P K read).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (period_increment p c d P K r u hP hd (le_of_lt direct))
  · let a := monus P r
    let Δ := le P (r+u) :: Γ
    let b := monus (r+u) P
    have atP := eq_add_of_le (le_of_lt hr)
    have cut := eq_add_of_le wrap
    have shape : Δ ⊢[PRAAx] r+u ≐ P*one+b := by ipra_lc natEq cut
    have split : Δ ⊢[PRAAx] u ≐ a+b := by ipra_lc natEq cut+natEq atP
    change Δ ⊢[PRAAx] le (succ r) P at hr
    have hb : Δ ⊢[PRAAx] lt b P := by
      change Δ ⊢[PRAAx] le (succ b) P
      have e := natEq cut
      ipra_le sl hr+sl hu using linear_combination e
    have pos := Common.pos_of_one_le hP
    have remainder := (congrAp2 remF shape (.eqRefl P)).eqTrans
      ((rem_add_mul pos one b).eqTrans (rem_of_lt pos hb))
    have adj : Δ ⊢[PRAAx] le a P := GaussianMonicResidualRadius.monus_le_left P r
    have fitA : Δ ⊢[PRAAx] le a (b+u) := by
      have e := natEq split
      ipra_le 2*𝔞 b using linear_combination e
    have fitB : Δ ⊢[PRAAx] le b (a+u) := by
      have e := natEq split
      ipra_le 2*𝔞 a using linear_combination e
    have near := period_distance p c d P K a b u hP hd adj (le_of_lt hb) fitB fitA
    exact distance_congr (period_index p c d P K remainder).eqSymm
      (period_reflect p c d P K r (le_of_lt hr)) (.eqRefl _) (.eqRefl _) near

/-- When the kernel coordinate u is near the upper seam, the
same two period values instead differ by a step of length P−u. -/
theorem cyclic_increment_complement (p c d P K r u : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] lt r P) (hu : Γ ⊢[PRAAx] le u P) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K (rem (r+u) P)) (period p c d P K r)
      (incrementError p c d P K (monus P u)) (incrementUnits p d P) := by
  let a := rem (r+u) P
  let v := monus P u
  have pos := Common.pos_of_one_le hP
  have ha : Γ ⊢[PRAAx] lt a P := (div_mod_at pos).andE₂
  have hv : Γ ⊢[PRAAx] le v P := GaussianMonicResidualRadius.monus_le_left P u
  have sv := eq_add_of_le hu
  have split : Γ ⊢[PRAAx] (r+u)+v ≐ P*one+r := by ipra_lc -natEq sv
  have remRead : Γ ⊢[PRAAx] rem (a+v) P ≐ r := by
    have reduce := rem_add_congr pos (Division.rem_idempotent (x := r+u) pos) (.eqRefl (rem v P))
    exact reduce.eqTrans ((congrAp2 remF split (.eqRefl P)).eqTrans
      ((rem_add_mul pos one r).eqTrans (rem_of_lt pos hr)))
  have oriented := distance_congr (period_index p c d P K remRead) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (cyclic_increment p c d P K a v hP hd ha hv)
  exact distance_symmetric _ _ _ _ (increment_units_positive p d P hP hd) oriented

#print axioms cyclic_increment
#print axioms cyclic_increment_complement

end LeanProofs.IPRA.Analysis.GaussianFourierCyclicPeriodizationIncrement
