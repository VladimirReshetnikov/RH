import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallCharacterFixedBandReport
import IPRADerivations.Foundations.BoundedSyntaxBackwardInduction

/-! Decide the three small moduli inside the original arithmetic.
A minimum hypothesis survives only outside their common ordinate band. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterBandDispatch

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open PrincipalPoleOrdinateFloor (height)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open CountedGridResolutionTerm (resolutionT)
open RetainedReportVertexMinimum (minimumAt subst_minimumAt)
open RetainedNearRealAxisReport (width)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def bandWidth (exactWidth : Bool) (q : PTm n) := if exactWidth then width q zero else unit (num 135)

private theorem subst_bandWidth {m : ℕ} (σ : Fin n → PTm m) (exactWidth : Bool) (q : PTm n) :
    Syn.subst σ (bandWidth exactWidth q) = bandWidth exactWidth (Syn.subst σ q) := by
  cases exactWidth <;> simp only [bandWidth, Bool.false_eq_true, if_false, if_true, width,
    RetainedTaylorValueLipschitz.cap,RetainedTaylorDegreeBudget.subst_magnitude,RetainedTaylorDegreeBudget.subst_outerNumerator,
    subst_unit,PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_zero,PTm.subst_succ,one]

private def outsideFor (exactWidth : Bool) (q S H j : PTm n) : Fm PTm n :=
  ((neg (q ≐ num 3) ⋏ neg (q ≐ num 4)) ⋏ neg (q ≐ num 6)) ⋎ lt S (bandWidth exactWidth q*height j (S*H))

def outside (q S H j : PTm n) := outsideFor false q S H j

/-- Keep the exact modulus-dependent coefficient in the original
height-zero chart, including the final integer rounding. -/
def outsideExact (q S H j : PTm n) := outsideFor true q S H j

private def query (exactWidth : Bool) (q y N S i j : PTm n) : Fm PTm n :=
  let J := reportJT q y
  let H := J+num 8
  le (bandWidth exactWidth q*height j (S*H)) S ⟶ minimumAt q J (resolutionT q (reportLT N) H) S H i j

ipra_subst query [subst_bandWidth,subst_minimumAt,subst_reportJT,subst_reportLT,PrincipalTaylorPrescribedAcceptance.subst_resolutionT,
  subst_unit,height,Foundations.GapDecision.zabs,Probability.Variance.ad,subst_le,
  PTm.subst_mul,PTm.subst_add,PTm.subst_monus,PTm.subst_num]

private theorem specialize (exactWidth : Bool) (q : ℕ) {r : ℕ} (p : TwoResidueCharacterAxis.periodLaw q r)
    (hq : Γ ⊢[PRAAx] le one (num q : PTm n)) (hr : Γ ⊢[PRAAx] le two (num r : PTm n))
    (small : Γ ⊢[PRAAx] le (succ (num q) : PTm n) (num 8))
    (y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    Γ ⊢[PRAAx] query exactWidth (num q) y N S i j := by
  let Q : PTm n := num q
  let J := reportJT Q y
  let H := J+num 8
  have bound : Γ ⊢[PRAAx] le (width Q zero) (bandWidth exactWidth Q) := by
    cases exactWidth
    · exact SmallCharacterFixedBandReport.small_width_bound Q small
    · exact le_refl _
  refine .impI ?_
  exact SmallCharacterFixedBandReport.minimum q r p hq.wk hr.wk y N S i j hS.wk half.wk right.wk
    (le_trans (mul_le_mul_right (height j (S*H)) bound.wk) Prf.hyp0)

private theorem move (exactWidth : Bool) (q Q y N S i j : PTm n) (e : Γ ⊢[PRAAx] q ≐ Q)
    (h : Γ ⊢[PRAAx] query exactWidth q y N S i j) : Γ ⊢[PRAAx] query exactWidth Q y N S i j := by
  let up (x : PTm n) := Syn.shift x
  let P := query exactWidth (var 0) (up y) (up N) (up S) (up i) (up j)
  have term (x : PTm n) : P.subst (Syn.inst x) = query exactWidth x y N S i j := by
    simp only [P,up,subst_query,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact term Q ▸ Foundations.BoundedSyntaxBackwardInduction.inst_congr P e ((term q).symm ▸ h)

private theorem dispatch (exactWidth : Bool) (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outsideFor exactWidth q S H j ⟶ T) → (Γ ⊢[PRAAx] T) := by
  intro J H T prior
  let X := bandWidth exactWidth q*height j (S*H)
  refine (lt_or_le S X).orE (prior.wk.impE (.orI₂ Prf.hyp0)) ?_
  let Δ := le X S :: Γ
  have three := specialize exactWidth 3 SmallCharacterPeriods.three (Γ := Δ) (Common.one_le_succ two) (le_refl two)
    (le_of_eq_add (d := num 4) (by ipra_ring)) y N S i j hS.wk half.wk right.wk
  have four := specialize exactWidth 4 SmallCharacterPeriods.four (Γ := Δ) (Common.one_le_succ (num 3)) (le_succ_self two)
    (le_of_eq_add (d := num 3) (by ipra_ring)) y N S i j hS.wk half.wk right.wk
  have six := specialize exactWidth 6 SmallCharacterPeriods.six (Γ := Δ) (Common.one_le_succ (num 5))
    (le_of_eq_add (d := num 3) (by ipra_ring)) (le_succ_self (num 7)) y N S i j hS.wk half.wk right.wk
  have band : Δ ⊢[PRAAx] le X S := Prf.hyp0
  refine (eq_or_ne (Γ := Δ) q (num 3)).orE ?_ ?_
  · exact (move exactWidth (num 3) q y N S i j Prf.hyp0.eqSymm three.wk).impE band.wk
  · let Δ₃ := neg (q ≐ num 3) :: Δ
    refine (eq_or_ne (Γ := Δ₃) q (num 4)).orE ?_ ?_
    · exact (move exactWidth (num 4) q y N S i j Prf.hyp0.eqSymm four.wk.wk).impE band.wk.wk
    · let Δ₄ := neg (q ≐ num 4) :: Δ₃
      refine (eq_or_ne (Γ := Δ₄) q (num 6)).orE ?_ ?_
      · exact (move exactWidth (num 6) q y N S i j Prf.hyp0.eqSymm six.wk.wk.wk).impE band.wk.wk.wk
      · exact prior.wk.wk.wk.wk.impE (.orI₁ (.andI (.andI hyp2 Prf.hyp1) Prf.hyp0))

theorem minimum_of_outside (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outside q S H j ⟶ T) → (Γ ⊢[PRAAx] T) :=
  dispatch false q y N S i j hS half right

theorem minimum_of_outside_exact (q y N S i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (half : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (num 4*S)) :
    let J := reportJT q y
    let H := J+num 8
    let T := minimumAt q J (resolutionT q (reportLT N) H) S H i j
    (Γ ⊢[PRAAx] outsideExact q S H j ⟶ T) → (Γ ⊢[PRAAx] T) :=
  dispatch true q y N S i j hS half right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallCharacterBandDispatch
