import IPRADerivations.Algebra.FTABounds
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfPiName
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtBrackets
import IPRADerivations.Analysis.Integration.Quadrature.BaselRiemann
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CompensatedLiftAndSampledWitness
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DirectJetAndFrameColumnBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmDyadic
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmReprice
import IPRADerivations.AnalyticNumberTheory.Riemann.BinaryLogarithmBounds
import IPRADerivations.Combinatorics.FactorialGrowth
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.PowerTactics

/-! # Powered `2π` quadrature brackets and later-sample jet bounds

Extracts and generalizes the one-sided rational approximation to `2π` from
`FinalLevelPiBracket` and the powered reciprocal-jet transport from
`TerminalRateJetPi` to arbitrary arity `n` strictly outside `GRH/` with zero
`GRH/` imports. Composes directly with `under_direct_jet_sample` and
`under_jet_reciprocal`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.PoweredPiBracketBounds

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog lt_blog_all)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.Combinatorics.FactorialGrowth (fact_mono)
open BaselQuadrature (Qb inst_Qb uq u_eq)
open CompensatedLiftAndSampledWitness
  (diagramPrice jetPrice jetProduct scaledJet under_jet_reciprocal)
open DirectJetAndFrameColumnBounds
  (directJetDenominator directJetNumerator under_direct_jet_sample)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaHalfPiName (clearing grid_coherence meshAt meshIndex observation unit_mono)
open GaussianRationalDistanceOrder (distance_radius_mono)
open Products (fact)
open RationalLogarithmRate (change_scale under under_mono under_ratio_power under_two)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gridBody : PTm 2 := two * (fstT (var 1) * Qb)

private theorem grid_body_at (i M L : PTm n) :
    Γ ⊢[PRAAx] inst2 gridBody i (pairT M L) ≐ two * (M * M) * uq i M L := by
  have e : inst2 gridBody i (pairT M L) = two * (fstT (pairT M L) * inst2 Qb i (pairT M L)) := by
    simp [gridBody, inst2, two]
  rw [e]
  exact (congrMul (.eqRefl _) (congrMul (fst_pair M L) (inst_Qb i M L))).eqTrans (by ipra_ring)

private theorem grid_lower (m L : PTm n) (hL : Γ ⊢[PRAAx] le (two * (succ m * succ m)) L) :
    Γ ⊢[PRAAx] le (fact L) (two * BaselQuadrature.Q (succ m) L) := by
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
    have add := add_le_add_left (a * a) (Common.mul_le_mul (le_of_lt hi) (le_of_lt hi))
    have e := u_eq hi hL
    have med : _ ⊢[PRAAx] le ((a * a + var 0 * var 0) * uq (var 0) a l)
        (two * (a * a) * uq (var 0) a l) :=
      le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right _ add)
    exact le_congr e.eqSymm (grid_body_at _ _ _).eqSymm med)
  have read := sum_scale_bounded (Γ := Γ) gridBody Qb M (two * M) y y (by
    ipra_enter [_hi]
    change _ ⊢[PRAAx] inst2 gridBody (var 0) (Syn.shift y) ≐
      (two * Syn.shift M) * inst2 Qb (var 0) (Syn.shift y)
    rw [shiftY, shiftM]
    let a := succ (Syn.shift m)
    let l := Syn.shift L
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have reorder : Δ ⊢[PRAAx] two * (a * a) * uq (var 0) a l ≐ (two * a) * (a * uq (var 0) a l) := by
      ipra_ring
    exact (grid_body_at _ _ _).eqTrans (reorder.eqTrans
      (congrMul (.eqRefl _) (inst_Qb _ _ _).eqSymm)))
  have regroup : Γ ⊢[PRAAx] (two * M) * BaselQuadrature.Q M L ≐ M * (two * BaselQuadrature.Q M L) := by
    ipra_ring
  exact mul_le_cancel (d' := m) (le_congr (.eqRefl _) (read.eqTrans regroup) lower)

def piNum (p : PTm n) : PTm n := num 4 * BaselQuadrature.Q (meshAt p) (clearing p)
def piDen (p : PTm n) : PTm n := fact (clearing p)

/-- Lower endpoint for `2π`, deducting twice the worst-case error between `p` and any later grid. -/
def numerator (p : PTm n) : PTm n := monus (two * piNum p * unit p) (num 4 * piDen p)
def denominator (p : PTm n) : PTm n := piDen p * unit p

/-- Dyadic precision paying the entire powered `2π` denominator. -/
def precision (k : PTm n) : PTm n := num 3 + succ (blog k)

theorem pi_num_bounds (p : PTm n) :
    Γ ⊢[PRAAx] le (two * piDen p) (piNum p) ⋏ le (piNum p) (num 4 * piDen p) := by
  have lo : Γ ⊢[PRAAx] le (piDen p) (two * BaselQuadrature.Q (meshAt p) (clearing p)) :=
    grid_lower (Γ := Γ) (meshIndex p) (clearing p) (le_refl _)
  exact .andI (by ipra_le [piNum] 2 * sl lo)
    (mul_le_mul_left (num 4) (BaselRiemann.Q_le (Γ := Γ) (M₀ := meshIndex p) (L := clearing p) (le_refl _)))

theorem two_piNum_unit_eq (p : PTm n) :
    Γ ⊢[PRAAx] two * piNum p * unit p ≐ num 4 * piDen p + numerator p :=
  eq_add_of_le (by
    have h1 := (pi_num_bounds (Γ := Γ) p).andE₁
    have hu := unit_positive (Γ := Γ) p
    ipra_le 2 * 𝔞 (unit p) * sl h1 + 4 * 𝔞 (piDen p) * sl hu)

theorem size_bounds (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le one (denominator p) ⋏ le (two * denominator p) (numerator p) ⋏
      le (numerator p) (num 8 * denominator p) := by
  have den := factorial_positive (Γ := Γ) (clearing p)
  have uTwo : Γ ⊢[PRAAx] le two (unit p) :=
    le_congr (pw_one two) (.eqRefl _) (unit_mono one p hp)
  have e := two_piNum_unit_eq (Γ := Γ) p
  ipra_rcases pi_num_bounds (Γ := Γ) p as ⟨sz1, sz2⟩
  refine .andI (Common.one_le_mul _ _ den (unit_positive p)) (.andI ?_ ?_)
  · ipra_le [denominator] 2 * 𝔞 (unit p) * sl sz1 + 2 * 𝔞 (piDen p) * sl uTwo with -natEq e
  · ipra_le [denominator] 2 * 𝔞 (unit p) * sl sz2 + 4 * 𝔞 (piDen p) with natEq e

theorem later_grid_bounds (p q : PTm n) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (numerator p * piDen q) (denominator p * (two * piNum q)) ⋏
      le (denominator p * (two * piNum q)) (numerator p * piDen q + num 8 * piDen p * piDen q) := by
  let U := unit p
  let V := unit q
  have hu := unit_positive (Γ := Γ) p
  have hv := unit_positive (Γ := Γ) q
  have cmp : Γ ⊢[PRAAx] le ((U + V) * U) (two * (U * V)) := by
    ipra_le [U, V] 𝔞 U * sl (unit_mono p q hpq)
  have dist := distance_radius_mono (observation p) (observation q) (U + V) (U * V) two U
    (by ipra_pos [hu, hv] using [U, V]) hu cmp (grid_coherence p q)
  have dp := factorial_positive (Γ := Γ) (clearing p)
  have dq := factorial_positive (Γ := Γ) (clearing q)
  ipra_rcases GaussianGammaHalfSqrtBrackets.fraction_gap (piNum p) (piDen p) (piNum q) (piDen q)
    two U dp dq hu dist as ⟨g1, g2⟩
  have e := two_piNum_unit_eq (Γ := Γ) p
  exact .andI (by ipra_le! with [g1, e] using [U, denominator])
    (by ipra_le! with [g2, e] using [U, denominator])

private theorem power_growth (a e k : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (pay : Γ ⊢[PRAAx] le (two * (k * e)) a) :
    Γ ⊢[PRAAx] le (pw (a + e) k) (two * pw a k) := by
  let body : PTm 2 := var 1
  let y := pairT a e
  have s : Syn.shift y = pairT (Syn.shift a) (Syn.shift e) := by simp [y, Syn.shift]
  have prod := prod_const_of (Γ := Γ) (FTABounds.pB body) k (a + e) y (by
    ipra_enter [_hi]
    change _ ⊢[PRAAx] inst2 (FTABounds.pB body) (var 0) (Syn.shift y) ≐ Syn.shift a + Syn.shift e
    rw [s]
    simpa [body, inst2] using FTABounds.pB_at body (var 0) (Syn.shift a) (Syn.shift e))
  have sum := (sum_congr_bounded (Γ := Γ) (FTABounds.aB body) body y e k (by
    ipra_enter [_hi]
    change _ ⊢[PRAAx] inst2 (FTABounds.aB body) (var 0) (Syn.shift y) ≐
      inst2 body (var 0) (Syn.shift e)
    rw [s]
    exact FTABounds.aB_at body (var 0) (Syn.shift a) (Syn.shift e))).eqTrans (sum_const_param k e)
  have bound : Γ ⊢[PRAAx] le (pw (a + e) k * monus a (k * e)) (pw a k * a) :=
    le_congr (congrMul prod (congrMonus (.eqRefl a) sum)) (.eqRefl _) (FTABounds.prod_bound body k a e)
  have ke : Γ ⊢[PRAAx] le (k * e) a := by ipra_le sl pay + 𝔞 (k * e)
  have reserve : Γ ⊢[PRAAx] le a (two * monus a (k * e)) := by
    ipra_le sl pay with -2 * natEq (eq_add_of_le ke)
  have scaled : Γ ⊢[PRAAx] le (pw (a + e) k * a) ((two * pw a k) * a) := by
    ipra_le 𝔞 (pw (a + e) k) * sl reserve + 2 * sl bound
  exact mul_le_cancel_at (Common.pos_of_one_le ha)
    (le_congr (mul_comm _ _) (mul_comm _ _) scaled)

theorem precision_positive (k : PTm n) : Γ ⊢[PRAAx] le one (precision k) := by
  ipra_pos using [precision]

theorem later_power_bounds (k q : PTm n) (hq : Γ ⊢[PRAAx] le (precision k) q) :
    let p := precision k
    let X := numerator p * piDen q
    let Y := denominator p * (two * piNum q)
    Γ ⊢[PRAAx] le (pw X k) (pw Y k) ⋏ le (pw Y k) (two * pw X k) := by
  intro p X Y
  let E := num 8 * piDen p * piDen q
  ipra_rcases size_bounds p (precision_positive (Γ := Γ) k) as ⟨s1, s2, _⟩
  have hnum : Γ ⊢[PRAAx] le one (numerator p) := by ipra_le 2 * sl s1 + sl s2 + 1
  have hX : Γ ⊢[PRAAx] le one X :=
    Common.one_le_mul _ _ hnum (factorial_positive (clearing q))
  ipra_rcases later_grid_bounds p q hq as ⟨g1, g2⟩
  have read : Γ ⊢[PRAAx] num 8 * pw two (succ (blog k)) ≐ unit p :=
    (congrMul (pw_numeral 2 3).eqSymm (.eqRefl _)).eqTrans (pw_add _ _ _).eqSymm
  have paid : Γ ⊢[PRAAx] le (num 8 * k) (unit p) :=
    le_congr (.eqRefl _) read (mul_le_mul_left (num 8) (le_of_lt (lt_blog_all k)))
  have err : Γ ⊢[PRAAx] le (two * (k * E)) X := by
    ipra_le [E, X, denominator] 2 * 𝔞 (piDen p * piDen q) * sl paid + 𝔞 (piDen q) * sl s2
  exact .andI (pw_le_pw k g1) (le_trans (pw_le_pw k g2) (power_growth X E k hX err))

theorem grid_positive (k j : PTm n) (hj : Γ ⊢[PRAAx] le (precision k) j) :
    let r := precision k
    Γ ⊢[PRAAx] le one (numerator r) ⋏ le one (denominator r) ⋏
      le one (two * piNum j) ⋏ le one (piDen j) := by
  intro r
  have size := size_bounds r (precision_positive (Γ := Γ) k)
  have hp := le_trans size.andE₁ (le_trans
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) size.andE₂.andE₁)
  have hd : Γ ⊢[PRAAx] le one (piDen j) := factorial_positive _
  have hy := le_trans (Common.one_le_mul _ _ hp hd) (later_grid_bounds r j hj).andE₁
  exact .andI hp (.andI size.andE₁ (.andI (OrderTactics.one_le_of_mul_right hy) hd))

/-- At any positive denominator the logarithmic charge for the entire powered `2π` correction is `1`. -/
theorem under_pi_powered (k j T : PTm n) (hj : Γ ⊢[PRAAx] le (precision k) j)
    (ht : Γ ⊢[PRAAx] le one T) :
    let r := precision k
    Γ ⊢[PRAAx] under (pw (denominator r * (two * piNum j)) k)
      (pw (numerator r * piDen j) k) T (ZT.ofNat T) := by
  intro r
  ipra_rcases grid_positive k j hj as ⟨hp, hq, hn, hd⟩
  have lo := pw_one_le (Common.one_le_mul _ _ hp hd) k
  have hi := pw_one_le (Common.one_le_mul _ _ hq hn) k
  have rate := under_mono (.andI hi lo) under_two (le_congr (Common.mul_one_right _).eqSymm
    (mul_comm _ _) (later_power_bounds k j hj).andE₂)
  exact change_scale (le_refl one) ht rate (by ipra_lc)

theorem align_jetProduct (b w u v_off E I D P Q A B : PTm n) :
    let K := E * (u * b + v_off * w)
    Γ ⊢[PRAAx] pw A K * (jetProduct b w u v_off E I D Q * pw (P * B) K) ≐
      jetProduct b w u v_off E I D B * (pw P K * pw (Q * A) K) := by
  dsimp only [jetProduct]
  ipra_pow_eq

theorem under_later_jet_powered (b w u v_off E I D M L p_exp j : PTm n) (J_price : ZT n)
    (hm : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le (precision p_exp) j)
    (h : Γ ⊢[PRAAx] under (pw (numerator (precision p_exp)) (E * (u * b + v_off * w)))
      (jetProduct b w u v_off E I D (denominator (precision p_exp))) (M * fact L) J_price) :
    let K := E * (u * b + v_off * w)
    Γ ⊢[PRAAx] under (pw (pw (two * piNum j) K) p_exp)
      (pw (jetProduct b w u v_off E I D (piDen j)) p_exp) (M * fact L)
      (ZT.ofNat p_exp * J_price + ZT.ofNat K * ZT.ofNat (M * fact L)) := by
  intro K
  have ht := Common.one_le_mul _ _ hm (factorial_positive L)
  have pos : Γ ⊢[PRAAx] le one (pw (two * piNum j) K) :=
    pw_one_le (grid_positive p_exp j hj).andE₂.andE₂.andE₁ K
  exact under_ratio_power p_exp K ht pos h (under_pi_powered p_exp j _ hj ht)
    (align_jetProduct b w u v_off E I D
      (numerator (precision p_exp)) (denominator (precision p_exp))
      (two * piNum j) (piDen j))

/-- Proves both the direct jet product bound and the powered reciprocal jet bound at any
later `2π` quadrature sample `j ≥ precision p_exp` from a single harmonic payment equation. -/
theorem under_directJet_and_reciprocal_at_pi_sample
    (b w u f I D p_lvl E V M L cp cn p_exp j : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one p_lvl)
    (huf : Γ ⊢[PRAAx] le u f) (hwb : Γ ⊢[PRAAx] le w b)
    (hj : Γ ⊢[PRAAx] le (precision p_exp) j)
    (fb : Γ ⊢[PRAAx] le (M * succ (fact b)) L)
    (fi : Γ ⊢[PRAAx] le (M * succ I) L) (fd : Γ ⊢[PRAAx] le (M * succ D) L)
    (fp : Γ ⊢[PRAAx] le (M * succ p_lvl) L)
    (fP : Γ ⊢[PRAAx] le (M * succ (numerator (precision p_exp))) L)
    (fQ : Γ ⊢[PRAAx] le (M * succ (denominator (precision p_exp))) L)
    (paid : Γ ⊢[PRAAx]
      E * cn + E * harmonicLogNumerator M (numerator (precision p_exp)) (fact L) + V ≐
        E * (fact L + cp) +
          (E * (harmonicLogNumerator M I (fact L) +
              harmonicLogNumerator M (denominator (precision p_exp)) (fact L)) +
            harmonicLogNumerator M D (fact L))) :
    let v_off := monus f u
    let S := u * b + v_off * w
    let J := u * scaledJet M L E V b + v_off * scaledJet M L E V w
    Γ ⊢[PRAAx]
      under (directJetDenominator b w u f E I D (piDen j))
        (directJetNumerator E S (piNum j)) (M * fact L)
        (diagramPrice M (fact L) J E S f zero zero zero cp cn) ⋏
      under (pw (directJetNumerator E S (piNum j)) p_exp)
        (pw (directJetDenominator b w u f E I D (piDen j)) p_exp) (M * fact L)
        (ZT.ofNat p_exp * jetPrice M (fact L) E cp cn S J +
          ZT.ofNat (E * S) * ZT.ofNat (M * fact L)) := by
  intro v_off S J
  ipra_rcases grid_positive p_exp j hj as ⟨hP_pi, hQ_pi, hpi_num, hpi_den⟩
  have hpi_cross : Γ ⊢[PRAAx]
      le (piDen j * numerator (precision p_exp))
        ((two * piNum j) * denominator (precision p_exp)) :=
    le_congr (mul_comm _ _) (mul_comm _ _) (later_grid_bounds (precision p_exp) j hj).andE₁
  have hdir := under_direct_jet_sample b w u f I D p_lvl E V M L cp cn
    (numerator (precision p_exp)) (denominator (precision p_exp)) (piNum j) (piDen j)
    hm hi hD hp hP_pi hQ_pi hpi_num hpi_den hpi_cross huf hwb fb fi fd fp fP fQ paid
  have fw : Γ ⊢[PRAAx] le (M * succ (fact w)) L :=
    le_trans (mul_le_mul_left M (Order.succ_le_succ (fact_mono hwb))) fb
  have hrec := under_jet_reciprocal b w u v_off E I D
    (numerator (precision p_exp)) (denominator (precision p_exp)) M L cp cn V
    hm hi hD hP_pi hQ_pi fb fw fi fd fP fQ paid
  exact .andI hdir (under_later_jet_powered b w u v_off E I D M L p_exp j
    (jetPrice M (fact L) E cp cn S J) hm hj hrec)

#print axioms pi_num_bounds
#print axioms two_piNum_unit_eq
#print axioms size_bounds
#print axioms later_grid_bounds
#print axioms precision_positive
#print axioms later_power_bounds
#print axioms grid_positive
#print axioms under_pi_powered
#print axioms align_jetProduct
#print axioms under_later_jet_powered
#print axioms under_directJet_and_reciprocal_at_pi_sample

end LeanProofs.IPRA.Analysis.PoweredPiBracketBounds
