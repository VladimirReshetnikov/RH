import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtBrackets
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfPiName
import IPRADerivations.Analysis.Integration.Quadrature.BaselRiemann
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint
import IPRADerivations.Algebra.FTABounds
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumOrder

/-! A one-sided rational approximation to twice π for the powered
final-level target, read from the original arctangent quadrature. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPiBracket

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog lt_blog_all)
open LeanProofs.IPRA.Analysis
open BaselQuadrature (Qb inst_Qb uq u_eq)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaHalfPiName (clearing grid_coherence meshAt meshIndex observation unit_mono)
open GaussianRationalDistanceOrder (distance_radius_mono)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

private def gridBody : PTm 2 := two*(fstT (var 1)*Qb)

private theorem grid_body_at (i M L : PTm n) :
    Γ ⊢[PRAAx] inst2 gridBody i (pairT M L) ≐ two*(M*M)*uq i M L := by
  have e : inst2 gridBody i (pairT M L) = two*(fstT (pairT M L)*inst2 Qb i (pairT M L)) := by
    simp [gridBody, inst2, two]
  rw [e]
  exact (congrMul (.eqRefl _) (congrMul (fst_pair M L) (inst_Qb i M L))).eqTrans (by ipra_ring)

private theorem grid_lower (m L : PTm n) (hL : Γ ⊢[PRAAx] le (two*(succ m*succ m)) L) :
    Γ ⊢[PRAAx] le (fact L) (two*BaselQuadrature.Q (succ m) L) := by
  let M := succ m
  let y := pairT M L
  have shiftY : Syn.shift y = pairT (succ (Syn.shift m)) (Syn.shift L) := by simp [y, M, Syn.shift]
  have shiftM : Syn.shift M = succ (Syn.shift m) := by simp [M, Syn.shift]
  have lower := uniform_bound_le_sum (Γ := Γ) gridBody (N := M) (L := fact L) (x := y) (by
    ipra_enter [hi] with [hL] using [fact]
    change _ ⊢[PRAAx] lt (var 0) (Syn.shift M) at hi
    change _ ⊢[PRAAx] le (fact (Syn.shift L)) (inst2 gridBody (var 0) (Syn.shift y))
    rw [shiftM] at hi
    rw [shiftY]
    let a := succ (Syn.shift m)
    let l := Syn.shift L
    change _ ⊢[PRAAx] lt (var 0) a at hi
    have add := add_le_add_left (a*a) (Common.mul_le_mul (le_of_lt hi) (le_of_lt hi))
    have e := u_eq hi hL
    have med : _ ⊢[PRAAx] le ((a*a+var 0*var 0)*uq (var 0) a l) (two*(a*a)*uq (var 0) a l) :=
      le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right _ add)
    exact le_congr e.eqSymm (grid_body_at _ _ _).eqSymm med)
  have read := sum_scale_bounded (Γ := Γ) gridBody Qb M (two*M) y y (by
    ipra_enter [_hi]
    change _ ⊢[PRAAx] inst2 gridBody (var 0) (Syn.shift y) ≐
      (two*Syn.shift M)*inst2 Qb (var 0) (Syn.shift y)
    rw [shiftY, shiftM]
    let a := succ (Syn.shift m)
    let l := Syn.shift L
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have reorder : Δ ⊢[PRAAx] two*(a*a)*uq (var 0) a l ≐ (two*a)*(a*uq (var 0) a l) := by ipra_ring
    exact (grid_body_at _ _ _).eqTrans (reorder.eqTrans
      (congrMul (.eqRefl _) (inst_Qb _ _ _).eqSymm)))
  have regroup : Γ ⊢[PRAAx] (two*M)*BaselQuadrature.Q M L ≐ M*(two*BaselQuadrature.Q M L) := by ipra_ring
  exact mul_le_cancel (d' := m) (le_congr (.eqRefl _) (read.eqTrans regroup) lower)

def piNum (p : PTm n) : PTm n := num 4*BaselQuadrature.Q (meshAt p) (clearing p)
def piDen (p : PTm n) : PTm n := fact (clearing p)

/-- Lower endpoint for twice π. The correction is twice the
worst-case error between the `p` grid and any later grid. -/
def numerator (p : PTm n) : PTm n := monus (two*piNum p*unit p) (num 4*piDen p)
def denominator (p : PTm n) : PTm n := piDen p*unit p

private theorem pi_num_bounds (p : PTm n) :
    Γ ⊢[PRAAx] le (two*piDen p) (piNum p) ⋏ le (piNum p) (num 4*piDen p) := by
  have lo := grid_lower (Γ := Γ) (meshIndex p) (clearing p) (le_refl _)
  have hi := BaselRiemann.Q_le (Γ := Γ) (M₀ := meshIndex p) (L := clearing p) (le_refl _)
  let Qp := BaselQuadrature.Q (succ (meshIndex p)) (clearing p)
  have scale : Γ ⊢[PRAAx] two*(two*Qp) ≐ num 4*Qp := by ipra_ring
  exact .andI (le_congr (.eqRefl _) scale (mul_le_mul_left two lo))
    (mul_le_mul_left (num 4) hi)

private theorem correction (p : PTm n) :
    Γ ⊢[PRAAx] two*piNum p*unit p ≐ num 4*piDen p+numerator p := by
  have lo := mul_le_mul_left two (mul_le_mul_right (unit p) (pi_num_bounds (Γ := Γ) p).andE₁)
  have h := mul_le_mul_left (num 4*piDen p) (unit_positive (Γ := Γ) p)
  exact eq_add_of_le (le_trans (le_congr (by ipra_ring) (.eqRefl _) h)
    (le_congr (by ipra_ring) (by ipra_ring) lo))

/-- For precision at least one, the computed lower approximation to
twice π is between two and eight. -/
theorem size_bounds (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (denominator p) ⋏ le (two*denominator p) (numerator p) ⋏
      le (numerator p) (num 8*denominator p) := by
  have den := GammaEulerMesh.factorial_positive (Γ := Γ) (clearing p)
  have uTwo : Γ ⊢[PRAAx] le two (unit p) := le_congr (pw_one two) (.eqRefl _) (unit_mono one p hp)
  have e := natEq (correction (Γ := Γ) p)
  have sz := pi_num_bounds (Γ := Γ) p
  refine .andI (Common.one_le_mul _ _ den (unit_positive p)) (.andI ?_ ?_)
  · change Γ ⊢[PRAAx] le (two*(piDen p*unit p)) (numerator p)
    ipra_le 2 * 𝔞 (unit p) * sl sz.andE₁ + 2 * 𝔞 (piDen p) * sl uTwo with e
  · change Γ ⊢[PRAAx] le (numerator p) (num 8*(piDen p*unit p))
    ipra_le 2 * 𝔞 (unit p) * sl sz.andE₂ + 4 * 𝔞 (piDen p) with -e

/-- The actual twice-π grid at every later precision is between
`numerator p / denominator p` and that fraction plus `8 / 2^p`. -/
theorem later_grid_bounds (p q : PTm n) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (numerator p*piDen q) (denominator p*(two*piNum q)) ⋏
      le (denominator p*(two*piNum q)) (numerator p*piDen q+num 8*piDen p*piDen q) := by
  let U := unit p
  let V := unit q
  have hu := unit_positive (Γ := Γ) p
  have hv := unit_positive (Γ := Γ) q
  have cmp : Γ ⊢[PRAAx] le ((U+V)*U) (two*(U*V)) := by
    ipra_le 𝔞 U * sl (unit_mono p q hpq)
  have dist := distance_radius_mono (observation p) (observation q) (U+V) (U*V) two U
    (Common.one_le_mul U V hu hv) hu cmp (grid_coherence p q)
  have dp := GammaEulerMesh.factorial_positive (Γ := Γ) (clearing p)
  have dq := GammaEulerMesh.factorial_positive (Γ := Γ) (clearing q)
  have gap := GaussianGammaHalfSqrtBrackets.fraction_gap (piNum p) (piDen p) (piNum q) (piDen q)
    two U dp dq hu dist
  have e := natEq (correction (Γ := Γ) p)
  refine .andI ?_ ?_
  · change Γ ⊢[PRAAx] le (numerator p*piDen q) ((piDen p*U)*(two*piNum q))
    ipra_le 2 * sl gap.andE₁ with -𝔞 (piDen q) * e
  · change Γ ⊢[PRAAx] le ((piDen p*U)*(two*piNum q)) (numerator p*piDen q+num 8*piDen p*piDen q)
    ipra_le 2 * sl gap.andE₂ with 𝔞 (piDen q) * e

private theorem power_growth (a e k : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (pay : Γ ⊢[PRAAx] le (two*(k*e)) a) :
    Γ ⊢[PRAAx] le (pw (a+e) k) (two*pw a k) := by
  let body : PTm 2 := var 1
  let y := pairT a e
  have s : Syn.shift y = pairT (Syn.shift a) (Syn.shift e) := by simp [y, Syn.shift]
  have prod := prod_const_of (Γ := Γ) (FTABounds.pB body) k (a+e) y (by
    ipra_enter [_hi]
    change _ ⊢[PRAAx] inst2 (FTABounds.pB body) (var 0) (Syn.shift y) ≐ Syn.shift a+Syn.shift e
    rw [s]
    simpa [body,inst2] using FTABounds.pB_at body (var 0) (Syn.shift a) (Syn.shift e))
  have sum := (sum_congr_bounded (Γ := Γ) (FTABounds.aB body) body y e k (by
    ipra_enter [_hi]
    change _ ⊢[PRAAx] inst2 (FTABounds.aB body) (var 0) (Syn.shift y) ≐ inst2 body (var 0) (Syn.shift e)
    rw [s]
    exact FTABounds.aB_at body (var 0) (Syn.shift a) (Syn.shift e))).eqTrans (sum_const_param k e)
  have bound : Γ ⊢[PRAAx] le (pw (a+e) k*monus a (k*e)) (pw a k*a) :=
    le_congr (congrMul prod (congrMonus (.eqRefl a) sum)) (.eqRefl _) (FTABounds.prod_bound body k a e)
  have ke : Γ ⊢[PRAAx] le (k*e) a := le_trans (le_of_eq_add (d := k*e) (by ipra_ring)) pay
  have reserve : Γ ⊢[PRAAx] le a (two*monus a (k*e)) := by
    ipra_le sl pay with 2 * natEq (eq_add_of_le ke)
  have mono := mul_le_mul_left (pw (a+e) k) reserve
  have scaled : Γ ⊢[PRAAx] le (pw (a+e) k*a) ((two*pw a k)*a) :=
    le_trans mono (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two bound))
  exact mul_le_cancel_at (Common.pos_of_one_le ha)
    (le_congr (mul_comm _ _) (mul_comm _ _) scaled)

/-- A dyadic precision that pays the entire powered denominator. -/
def precision (k : PTm n) : PTm n := num 3+succ (blog k)

theorem precision_positive (k : PTm n) : Γ ⊢[PRAAx] le one (precision k) :=
  le_trans (Common.one_le_succ (blog k)) (le_add_left _ _)

/-- At this computed precision the lower approximation incurs at
most a factor two even after raising the denominator to `k`. -/
theorem later_power_bounds (k q : PTm n) (hq : Γ ⊢[PRAAx] le (precision k) q) :
    let p := precision k
    let X := numerator p*piDen q
    let Y := denominator p*(two*piNum q)
    Γ ⊢[PRAAx] le (pw X k) (pw Y k) ⋏ le (pw Y k) (two*pw X k) := by
  intro p X Y
  let E := num 8*piDen p*piDen q
  have size := size_bounds p (precision_positive (Γ := Γ) k)
  have pPositive : Γ ⊢[PRAAx] le one (numerator p) :=
    le_trans (Common.one_le_mul two (denominator p) Common.one_le_two size.andE₁) size.andE₂.andE₁
  have hX : Γ ⊢[PRAAx] le one X :=
    Common.one_le_mul _ _ pPositive (GammaEulerMesh.factorial_positive (clearing q))
  have grid := later_grid_bounds p q hq
  have read : Γ ⊢[PRAAx] num 8*pw two (succ (blog k)) ≐ unit p :=
    (congrMul (pw_numeral 2 3).eqSymm (.eqRefl _)).eqTrans (pw_add _ _ _).eqSymm
  have paid : Γ ⊢[PRAAx] le (num 8*k) (unit p) :=
    le_congr (.eqRefl _) read (mul_le_mul_left (num 8) (le_of_lt (lt_blog_all k)))
  have sizeLo := size.andE₂.andE₁
  change Γ ⊢[PRAAx] le (two*(piDen p*unit p)) (numerator p) at sizeLo
  have err : Γ ⊢[PRAAx] le (two*(k*E)) X := by
    dsimp only [E, X]
    ipra_le 2 * 𝔞 (piDen p) * 𝔞 (piDen q) * sl paid + 𝔞 (piDen q) * sl sizeLo
  exact .andI (pw_le_pw k grid.andE₁)
    (le_trans (pw_le_pw k grid.andE₂) (power_growth X E k hX err))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelPiBracket
