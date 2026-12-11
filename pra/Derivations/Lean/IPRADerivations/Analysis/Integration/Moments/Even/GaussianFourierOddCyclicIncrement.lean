import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodizationIncrement
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.FiniteSetExponential

/-! Continuity of the finite odd periodization across the cyclic seam,
with an explicit charge for its terminal first-moment observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierOddCyclicIncrement

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierOddPeriodization (firstWeight period subst_period)
open GaussianFourierOddPeriodizationIncrement (incrementError incrementUnits period_increment seam_distance stepError)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_same distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (distance_triangle)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem period_index (p c d P K : PTm n) {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] period p c d P K a ≐ period p c d P K b := by
  ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, .eqRefl c, .eqRefl d, .eqRefl P, .eqRefl K, eq] using [subst_period]

private theorem units_positive (p d P : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (incrementUnits p d P) :=
  positive_product _ _ hP (positive_product _ _ hd (unit_positive p))

private theorem increment_mono (p c d P K u v : PTm n) (uv : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] le (incrementError p c d P K u) (incrementError p c d P K v) := by
  unfold incrementError stepError
  ipra_le (32*𝔞 c*(𝔞 K)^3*𝔞 (unit p)+4*𝔞 K*𝔞 d*𝔞 (unit p))*sl uv

def cyclicError (p c d P K u A D : PTm n) : PTm n :=
  two*incrementError p c d P K u*D+two*A*incrementUnits p d P

/-- A forward step across the cyclic seam is the two in-period
increments plus the norm bound for the omitted terminal pair. -/
theorem cyclic_increment (p c d P K r u A D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r P) (hu : Γ ⊢[PRAAx] le u P)
    (endBound : Γ ⊢[PRAAx] bounded (firstWeight p (K*P) P c d) A D) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K (rem (r+u) P)) (period p c d P K r)
      (cyclicError p c d P K u A D) (incrementUnits p d P*D) := by
  let V := incrementUnits p d P
  let E := incrementError p c d P K u
  have hV := units_positive (Γ := Γ) p d P hP hd
  have hVD := positive_product (Γ := Γ) V D hV hD
  ipra_rcases lt_or_le (r+u) P as direct | wrap with [hP, hd, hD, hr, hu, endBound, hV, hVD]
  · have read := rem_of_lt (Common.pos_of_one_le hP) direct
    have close := period_increment p c d P K r u hP hd (le_of_lt direct)
    have pay : lt (r+u) P :: Γ ⊢[PRAAx] le (E*D) (cyclicError p c d P K u A D) := by
      unfold cyclicError
      change lt (r+u) P :: Γ ⊢[PRAAx] le (E*D) (two*E*D+two*A*V)
      ipra_le 𝔞 E*𝔞 D+2*𝔞 A*𝔞 V
    exact distance_radius_mono_same hVD pay
      (distance_radius_scale hV hD (distance_congr (period_index p c d P K read).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close))
  · let a := monus P r
    let b := monus (r+u) P
    let Δ := le P (r+u) :: Γ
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
    have leA : Δ ⊢[PRAAx] le a u := le_congr (.eqRefl _) split.eqSymm (le_add_right a b)
    have leB : Δ ⊢[PRAAx] le b u := le_congr (.eqRefl _) split.eqSymm (le_add_left b a)
    have first := distance_radius_mono_same hV (increment_mono p c d P K b u leB)
      (distance_congr (period_index p c d P K (zero_add b)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (period_increment p c d P K zero b hP hd (le_congr (zero_add b).eqSymm (.eqRefl _) (le_of_lt hb))))
    have middle := distance_symmetric _ _ _ _ hD (seam_distance p c d P K A D hP hD endBound)
    have last := distance_radius_mono_same hV (increment_mono p c d P K a u leA)
      (distance_congr (period_index p c d P K atP.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (period_increment p c d P K r a hP hd (le_congr atP (.eqRefl _) (le_refl P))))
    have edge := distance_triangle _ _ _ _ _ _ _ hV hD first middle
    have final := distance_triangle_same _ _ _ _ _ _ hVD edge (distance_radius_scale hV hD last)
    exact distance_congr (period_index p c d P K remainder).eqSymm (.eqRefl _)
      (by unfold cyclicError; change Δ ⊢[PRAAx] (E*D+(two*A)*V)+E*D ≐ two*E*D+two*A*V; ipra_ring) (.eqRefl _) final

/-- The same bound with the complementary step pays a shift through
the other orientation of the fundamental interval. -/
theorem cyclic_increment_complement (p c d P K r u A D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r P) (hu : Γ ⊢[PRAAx] le u P)
    (endBound : Γ ⊢[PRAAx] bounded (firstWeight p (K*P) P c d) A D) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P K (rem (r+u) P)) (period p c d P K r)
      (cyclicError p c d P K (monus P u) A D) (incrementUnits p d P*D) := by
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
    (cyclic_increment p c d P K a v A D hP hd hD ha hv endBound)
  exact distance_symmetric _ _ _ _ (positive_product _ _ (units_positive p d P hP hd) hD) oriented

#print axioms cyclic_increment
#print axioms cyclic_increment_complement

end LeanProofs.IPRA.Analysis.GaussianFourierOddCyclicIncrement
