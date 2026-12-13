import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope
import IPRADerivations.Core.BinderTactics

/-! A finite Cauchy--Riemann step for Fourier integrands. Summing
one strip row eliminates the horizontal difference through periodic
endpoints, and the full error is bounded by the number of nodes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierRowTransport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianRationalMatrixFiniteSums (negativeBody)
open GaussianInverseBinomialRows (pairAddBody)
open MetricTactics (bounded_of_distance_zero)
open QSumTactics (qsum_distance_bounded qsum_read_sub qsum_read_mul_left qsum_compile_sub qsum_compile_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cell (f : PTm 2) (x y vstep E D i : PTm n) : Fm PTm n :=
  distanceBounded (qsub (inst2 f i y) (inst2 f i x))
    (qmul vstep (qsub (inst2 f (succ i) x) (inst2 f i x))) E D

def localRows (f : PTm 2) (L x y vstep E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    cell f (Syn.shift x) (Syn.shift y) (Syn.shift vstep) (Syn.shift E) (Syn.shift D) (var 0))

ipra_subst cell
ipra_subst localRows [Syn.subst_shift,Syn.shift_subst]

/-- A transverse increment summed across one row equals the
horizontal endpoint jump times the direction ratio, up to the sum
of the actual cell errors. -/
theorem drift (f : PTm 2) (L x y vstep E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] localRows f L x y vstep E D) :
    Γ ⊢[PRAAx] distanceBounded (qsub (sum f L y) (sum f L x))
      (qmul vstep (qsub (inst2 f L x) (inst2 f zero x))) (L*E) D := by
  let g := pairAddBody f (negativeBody f)
  let v := multiplyBody (forward f)
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      distanceBounded (inst2 g (var 0) (Syn.shift (pairT y x)))
        (inst2 v (var 0) (Syn.shift (pairT vstep x))) (Syn.shift E) (Syn.shift D)) := by
    unfold localRows at h
    refine .allI (.impI ?_)
    let sh := fun (t : PTm n) => Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have r : Δ ⊢[PRAAx] cell f (sh x) (sh y) (sh vstep) (sh E) (sh D) i :=
      h.allOpen.wk.impE Prf.hyp0
    have left := qsum_read_sub (Γ := Δ) f f i (sh y) (sh x) (.eqRefl _) (.eqRefl _)
    have right := qsum_read_mul_left (Γ := Δ) (forward f) (sh vstep) i (sh x) (.eqRefl _)
    rw [forward_at] at right
    rw [QSumTactics.qsum_shift_pairT,QSumTactics.qsum_shift_pairT]
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) r
  have folded := qsum_distance_bounded g v L (pairT y x) (pairT vstep x) E D hD rows
  have left := qsum_compile_sub (Γ := Γ) f f L y x (.eqRefl _) (.eqRefl _)
  have right := qsum_compile_mul_left (Γ := Γ) vstep (forward f) L x (forward_sum f L x).eqSymm
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) folded

/-- Periodic horizontal endpoints remove the endpoint jump. -/
theorem periodic_drift (f : PTm 2) (L x y vstep E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] localRows f L x y vstep E D)
    (periodic : Γ ⊢[PRAAx] inst2 f L x ≐ inst2 f zero x) :
    Γ ⊢[PRAAx] distanceBounded (sum f L y) (sum f L x) (L*E) D := by
  have cancel := (qsub_congr periodic (.eqRefl _)).eqTrans (qsub_self _)
  have erase := (qmul_congr (.eqRefl vstep) cancel).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right vstep)
  exact bounded_of_distance_zero hD
    (distance_congr (.eqRefl _) erase (.eqRefl _) (.eqRefl _) (drift f L x y vstep E D hD h))

#print axioms drift
#print axioms periodic_drift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierRowTransport
