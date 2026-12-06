import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Euler.Logarithms.ParameterRates.Compact.GaussianEulerLogarithmicPathCompactTaylor
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope

/-!
# Actual compact path samples as finite parameter-telescope rows

One fixed two-variable term samples the original compact program at a
runtime path index and explicitly packed original data. Its forward and
slope rows retain independent requested precisions. The original path
source discharges every bounded row of the finite telescope; no local
Taylor or output estimate is supplied.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerLogarithmicPathCompactRows

open_ipra
open GaussianEulerLogarithmicPathCompactTaylor (point numerator denominator)
open GaussianEulerDerivativeParameterPath (increment)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianRationalParameterTelescope (localRows forward)
open GaussianRationalFiniteSum (multiply_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (z R B A h D a C E T N : PTm n) : Fm PTm n :=
  GaussianEulerDerivativeParameterPath.source z R B A h D ⋏
    (le one E ⋏ (le one a ⋏ (le (a+C) (E*T) ⋏ le (GaussianEulerLogarithmicMultiplier.logRadius E T) N)))
def fixedData (p j z R B h D N a C E T : PTm n) : PTm n :=
  pairT (pairT (pairT p j) (pairT z R))
    (pairT (pairT (pairT B h) (pairT D N)) (pairT (pairT a C) (pairT E T)))
def bodyTerm (i x : PTm n) : PTm n := point
  (fstT (fstT (fstT x))) i (sndT (fstT (fstT x))) (fstT (sndT (fstT x))) (sndT (sndT (fstT x)))
  (fstT (fstT (fstT (sndT x)))) (sndT (fstT (fstT (sndT x))))
  (fstT (sndT (fstT (sndT x)))) (sndT (sndT (fstT (sndT x))))
  (fstT (fstT (sndT (sndT x)))) (sndT (fstT (sndT (sndT x))))
  (fstT (sndT (sndT (sndT x)))) (sndT (sndT (sndT (sndT x))))
def body : PTm 2 := bodyTerm (var 0) (var 1)
def bodyF : PR 2 := PTm.toPR body

@[simp] theorem subst_point {m : ℕ} (σ : Fin n → PTm m) (p i j z R B h D N a C E T : PTm n) :
    Syn.subst σ (point p i j z R B h D N a C E T) = point (Syn.subst σ p) (Syn.subst σ i) (Syn.subst σ j)
      (Syn.subst σ z) (Syn.subst σ R) (Syn.subst σ B) (Syn.subst σ h) (Syn.subst σ D) (Syn.subst σ N)
      (Syn.subst σ a) (Syn.subst σ C) (Syn.subst σ E) (Syn.subst σ T) := by simp [GaussianEulerLogarithmicPathCompactTaylor.point]
ipra_subst source
ipra_subst fixedData
ipra_subst bodyTerm

theorem body_term_at (i p j z R B h D N a C E T : PTm n) : Γ ⊢[PRAAx]
    bodyTerm i (fixedData p j z R B h D N a C E T) ≐ point p i j z R B h D N a C E T := by
  have l := fst_pair (Γ := Γ) (pairT (pairT p j) (pairT z R))
    (pairT (pairT (pairT B h) (pairT D N)) (pairT (pairT a C) (pairT E T)))
  have r := snd_pair (Γ := Γ) (pairT (pairT p j) (pairT z R))
    (pairT (pairT (pairT B h) (pairT D N)) (pairT (pairT a C) (pairT E T)))
  have pj := l.fstE
  have zr := l.sndE
  have bd := r.fstE
  have ae := r.sndE
  have bh := bd.fstE
  have dn := bd.sndE
  have ac := ae.fstE
  have et := ae.sndE
  ipra_congr
    (point (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
           (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13)
    with [pj.fstE, .eqRefl i, pj.sndE, zr.fstE, zr.sndE,
          bh.fstE, bh.sndE, dn.fstE, dn.sndE,
          ac.fstE, ac.sndE, et.fstE, et.sndE]
    using [bodyTerm, fixedData]

theorem body_at (i p j z R B h D N a C E T : PTm n) : Γ ⊢[PRAAx]
    inst2 body i (fixedData p j z R B h D N a C E T) ≐ point p i j z R B h D N a C E T := by
  simpa only [body,inst2,subst_bodyTerm,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    body_term_at (Γ := Γ) i p j z R B h D N a C E T

theorem program_at (i p j z R B h D N a C E T : PTm n) : Γ ⊢[PRAAx]
    ap2 bodyF i (fixedData p j z R B h D N a C E T) ≐ point p i j z R B h D N a C E T :=
  (toPR_eq (Γ := Γ) body ![i,fixedData p j z R B h D N a C E T]).eqTrans (body_at i p j z R B h D N a C E T)

theorem row_source (i z R B A h D a C E T N : PTm n)
    (hs : Γ ⊢[PRAAx] source z R B A h D a C E T N) (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx]
    GaussianEulerLogarithmicPathCompactTaylor.source z R B A h D a C E T N i :=
  .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI hs.andE₂.andE₂.andE₁
    (.andI hs.andE₂.andE₂.andE₂.andE₁ (.andI hi hs.andE₂.andE₂.andE₂.andE₂))))

theorem row_bound (i p r j z R B A h D a C E T N : PTm n)
    (hs : Γ ⊢[PRAAx] source z R B A h D a C E T N) (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx]
    distanceBounded (inst2 (forward body) i (fixedData p j z R B h D N a C E T))
      (inst2 (GaussianRationalFiniteSum.multiplyBody body) i (pairT (increment h D N) (fixedData r (succ j) z R B h D N a C E T)))
      (numerator p p r j R C E T N) (denominator p p r E N) := by
  rw [GaussianRationalParameterTelescope.forward_at]
  have exactLeft := qsub_congr (Γ := Γ) (body_at (succ i) p j z R B h D N a C E T) (body_at i p j z R B h D N a C E T)
  have exactRight := (multiply_body_at (Γ := Γ) body (increment h D N) i (fixedData r (succ j) z R B h D N a C E T)).eqTrans
    (qmul_congr (.eqRefl _) (body_at i r (succ j) z R B h D N a C E T))
  exact distance_congr exactLeft.eqSymm exactRight.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianEulerLogarithmicPathCompactTaylor.original_difference_observations p p r j z R B A h D a C E T N i (row_source i z R B A h D a C E T N hs hi))

/-- Every genuine bounded row of the finite parameter telescope follows
from the original path source at the actual compact precision pair. -/
theorem original_local_rows (p r j z R B A h D a C E T N : PTm n)
    (hs : Γ ⊢[PRAAx] source z R B A h D a C E T N) : Γ ⊢[PRAAx]
    localRows body body N (fixedData p j z R B h D N a C E T) (fixedData r (succ j) z R B h D N a C E T)
      (increment h D N) (numerator p p r j R C E T N) (denominator p p r E N) := by
  unfold localRows GaussianRationalRiemannRefinement.termsDistance
  ipra_enter [hi] with [hs]
  simpa [GaussianEulerLogarithmicPathCompactTaylor.numerator,
    GaussianEulerLogarithmicPathCompactTaylor.denominator,
    GaussianEulerLogarithmicPathCompactTaylor.quadraticNumerator,
    GaussianEulerLogarithmicPathCompactTaylor.quadraticDenominator, Syn.shift] using
    row_bound (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hi

theorem actual_original_path_compact_local_telescope_rows_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 14
    (source (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) ⟶
      localRows body body (var 13) (fixedData (var 0) (var 2) (var 3) (var 4) (var 5) (var 7) (var 8) (var 13) (var 9) (var 10) (var 11) (var 12))
        (fixedData (var 1) (succ (var 2)) (var 3) (var 4) (var 5) (var 7) (var 8) (var 13) (var 9) (var 10) (var 11) (var 12))
        (increment (var 7) (var 8) (var 13))
        (numerator (var 0) (var 0) (var 1) (var 2) (var 4) (var 10) (var 11) (var 12) (var 13))
        (denominator (var 0) (var 0) (var 1) (var 11) (var 13))) :=
  closeUniv 14 (.impI (original_local_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianEulerLogarithmicPathCompactRows
