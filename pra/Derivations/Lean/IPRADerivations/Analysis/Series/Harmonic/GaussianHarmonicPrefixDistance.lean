import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper
import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerMesh

/-! A finite comparison with a constant error and a reciprocal-index
error. Use one exact factorial denominator during the fold. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicDistance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (S_succ)
open GammaEulerMesh (factorial_positive factorial_quotient)
open GaussianCoefficientNameBounds (unit)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalFiniteSum (sum sum_succ sum_zero)
open GaussianRationalPowerDifference (distance_refl_zero)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liveRows (f g : PTm 2) (N x y A B D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
      (Syn.shift A*succ (var 0)+Syn.shift B) (Syn.shift D*succ (var 0)))

ipra_subst liveRows [Syn.shift_subst,Syn.subst_shift]

private theorem live_at (f g : PTm 2) (N x y A B D i : PTm n)
    (h : Γ ⊢[PRAAx] liveRows f g N x y A B D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) (A*succ i+B) (D*succ i) := by
  have e := h.allE i
  simp only [Fm.subst_imp,subst_lt,subst_distanceBounded,subst_inst2,
    PTm.subst_mul,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact .impE e hi

private def sumLaw (f g : PTm 2) (N x y A B D k : PTm n) : Fm PTm n :=
  let F := fact N
  le k N ⟶ distanceBounded (sum f k x) (sum g k y) (A*k*F+B*S k F) (D*F)

ipra_subst sumLaw [S,fact]

private theorem step (f g : PTm 2) (N x y A B D k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] liveRows f g N x y A B D)
    (hk : Γ ⊢[PRAAx] lt k N)
    (ih : Γ ⊢[PRAAx] distanceBounded (sum f k x) (sum g k y)
      (A*k*fact N+B*S k (fact N)) (D*fact N)) :
    Γ ⊢[PRAAx] distanceBounded (sum f (succ k) x) (sum g (succ k) y)
      (A*succ k*fact N+B*S (succ k) (fact N)) (D*fact N) := by
  let F := fact N
  let j := succ k
  let V := quo F j
  let X := A*k*F+B*S k F
  let Y := A*F+B*V
  have hF := factorial_positive (Γ := Γ) N
  have hj := Common.one_le_succ (Γ := Γ) k
  have hDF := positive_product D F hD hF
  have hDj := positive_product D j hD hj
  have div : Γ ⊢[PRAAx] j*V ≐ F := factorial_quotient j N hj hk
  have pay : Γ ⊢[PRAAx] le ((A*j+B)*(D*F)) (Y*(D*j)) := by
    apply le_of_eq_add (d := zero)
    have left : Γ ⊢[PRAAx] (A*j+B)*(D*F) ≐ A*j*D*F+B*D*F := by ipra_ring
    have right : Γ ⊢[PRAAx] Y*(D*j) ≐ A*j*D*F+B*D*(j*V) := by
      dsimp only [Y]
      ipra_ring
    exact right.eqTrans ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) div)).eqTrans
      (left.eqSymm.eqTrans ((add_zero _).eqSymm)))
  have row := distance_radius_mono _ _ _ _ Y (D*F) hDj hDF pay (live_at f g N x y A B D k h hk)
  have e : Γ ⊢[PRAAx] X+Y ≐ A*succ k*F+B*S (succ k) F := by
    have eq : Γ ⊢[PRAAx] X+Y ≐ A*(succ k)*F+B*(S k F+V) := by
      dsimp only [X,Y,j]
      ipra_ring
    exact eq.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (S_succ k F).eqSymm))
  exact distance_congr (GaussianRationalFiniteSum.sum_succ f k x).eqSymm (GaussianRationalFiniteSum.sum_succ g k y).eqSymm e (.eqRefl _)
    (sum_distance _ _ _ _ X Y (D*F) hDF ih row)

/-- Sum the actual row bounds A/D+B/(D(i+1)). Only the constant term
pays the length of the prefix. The reciprocal term pays its dyadic height. -/
theorem compare (f g : PTm 2) (N x y A B D r : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le N (unit r)) (h : Γ ⊢[PRAAx] liveRows f g N x y A B D) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (A*N+B*(one+r)) D := by
  let F := fact N
  let sh (t : PTm n) := Syn.shift t
  have hF := factorial_positive (Γ := Γ) N
  have hDF := positive_product D F hD hF
  have hs : Γ.map Fm.shift ⊢[PRAAx] liveRows f g (sh N) (sh x) (sh y) (sh A) (sh B) (sh D) := by
    simpa [sh,Fm.shift,Syn.shift] using h.shift
  have ds := Order.shift_one_le hD
  have all : Γ ⊢[PRAAx] .all (sumLaw f g (sh N) (sh x) (sh y) (sh A) (sh B) (sh D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_sumLaw]
    · simp only [sh,Syn.subst_inst_shift]
      have start : Γ ⊢[PRAAx] zero ≐ A*zero*F+B*S zero F :=
        (by ipra_ring : Γ ⊢[PRAAx] zero ≐ A*zero*F+B*zero).eqTrans
          (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (LeanProofs.IPRA.sum_zero hB F).eqSymm))
      exact .impI (distance_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm
        (GaussianRationalFiniteSum.sum_zero g y).eqSymm start.wk (.eqRefl _)
        (distance_refl_zero qzero (D*F) hDF.wk))
    · simp only [sh,subst_repl_shift]
      exact .impI (step f g (sh N) (sh x) (sh y) (sh A) (sh B) (sh D) (var 0)
        ds.wk.wk hs.wk.wk Prf.hyp0 (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0)))
  have last : Γ ⊢[PRAAx] sumLaw f g N x y A B D N := by
    simpa only [sh,subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N
  have harm := RationalHarmonicDyadicUpper.upper N r F hN
  have pay : Γ ⊢[PRAAx] le ((A*N*F+B*S N F)*D) ((A*N+B*(one+r))*(D*F)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_left (A*N*F*D) (mul_le_mul_left (B*D) harm))
  exact distance_radius_mono _ _ _ _ _ _ hDF hD pay (.impE last (le_refl _))

/-- For every `i < N` the rows `f i x` and `g i y` are within `C / (D·(i+1))` of each other. -/
def harmonicRows (f g : PTm 2) (N C D x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ distanceBounded
    (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
    (Syn.shift C) (Syn.shift D*succ (var 0)))

ipra_subst harmonicRows [Syn.shift_subst,Syn.subst_shift]

/-- A harmonic row hypothesis at one live index. -/
theorem row_at (f g : PTm 2) (N C D x y i : PTm n)
    (h : Γ ⊢[PRAAx] harmonicRows f g N C D x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) C (D*succ i) := by
  have e := h.allE i
  simp only [Fm.subst_imp,subst_lt,subst_distanceBounded,
    subst_inst2,PTm.subst_mul,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact e.impE hi

/-- **The distance of two sums with harmonic row errors.** Specializes `compare` to `A = 0`:
if the rows of two finite sums of length `N ≤ 2^L` are within `C / (D·(i+1))`, the sums are
within `C·(1+L) / D`. -/
theorem prefix_distance (f g : PTm 2) (N C D L x y : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] harmonicRows f g N C D x y) (hN : Γ ⊢[PRAAx] le N (unit L)) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (C*(one+L)) D := by
  have live : Γ ⊢[PRAAx] liveRows f g N x y zero C D := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    have hs : Γ.map Fm.shift ⊢[PRAAx] harmonicRows f g (sh N) (sh C) (sh D) (sh x) (sh y) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_harmonicRows] using h.shift
    simpa only [sh,i,Syn.shift,ConciseIPRA.PTm.subst_zero] using
      distance_congr (.eqRefl _) (.eqRefl _)
        (by ipra_ring : (lt i (sh N) :: Γ.map Fm.shift) ⊢[PRAAx] sh C ≐ zero*succ i+sh C) (.eqRefl _)
        (row_at f g (sh N) (sh C) (sh D) (sh x) (sh y) i hs.wk Prf.hyp0)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (compare f g N x y zero C D L hD hN live)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicDistance
