import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedFejerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFejerPointCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFejerRephase

/-! Quantitative uniqueness of normalized antiperiodic values from
their signed half-integer Fourier coefficient packet. The same
computable clock and scalar work at the origin and at the target. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFiniteFourierUniqueness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul canonical qmul_canonical)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bounded_product_one_right)
open GaussianRationalSyntheticDivision (qone)
open GaussianUniformFiniteSumBound (summandsBounded)
open TerminalVacuumJacobiFejerPointCompare (accuracy sampled pointCharge normalized_point)
open TerminalVacuumJacobiFejerRephase (compare_points)
open TerminalVacuumJacobiFourierDephase (dephaseBody dephaseData halfPhase halfIndex)
open TerminalVacuumJacobiSignedFejerRows (signedRows cost dephased_rows dephased_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def clock (M A Bf Bg U t : PTm n) := accuracy M (C*Bf) (C*Bg) (cost A Bf Bg U) U t
def phaseClock (M A Bf Bg U t : PTm n) := phasePrecisionFloor (clock M A Bf Bg U t)
def sectionSample (f : PTm 2) (p P M a x : PTm n) :=
  sampled (dephaseBody f) p P M a (dephaseData p P x)
def error (F G F₀ G₀ U B D : PTm n) :=
  B*TerminalVacuumSignedPhaseAdd.budget+
    C*(pointCharge F G U+(C*D)*pointCharge F₀ G₀ U)+D*TerminalVacuumSignedPhaseAdd.budget

private theorem half_bound (p P a : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (halfPhase p P a) C one := by
  have h := Common.one_le_mul two P Common.one_le_two hP
  exact root_sample_bounded p (two*P) _ h (le_of_lt (remainder_range (halfIndex a) _ h))

/-- Signed spectral agreement on one native finite mesh controls
the original section values at a rational vertex. Only the finite
Fejér approximation errors at that vertex and at the origin enter. -/
theorem compare (f g : PTm 2) (p P M a x y c A Bf Bg U t F G F₀ G₀ u v B D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (small : Γ ⊢[PRAAx] le M P) (ha : Γ ⊢[PRAAx] le a P)
    (hp : Γ ⊢[PRAAx] le (phaseClock M A Bf Bg U t) p)
    (hc : Γ ⊢[PRAAx] canonical c) (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (scale : Γ ⊢[PRAAx] bounded c U one)
    (capU : Γ ⊢[PRAAx] bounded u B one) (capV : Γ ⊢[PRAAx] bounded v D one)
    (capsF : Γ ⊢[PRAAx] summandsBounded f P x Bf one) (capsG : Γ ⊢[PRAAx] summandsBounded g P y Bg one)
    (fourier : Γ ⊢[PRAAx] signedRows f g p P M x y c A (unit (clock M A Bf Bg U t)))
    (originL : Γ ⊢[PRAAx] distanceBounded (sectionSample f p P M zero x) qone F₀ (unit t))
    (originR : Γ ⊢[PRAAx] distanceBounded (sectionSample g p P M zero y) qone G₀ (unit t))
    (left : Γ ⊢[PRAAx] distanceBounded (sectionSample f p P M a x) (qmul (halfPhase p P a) u) F (unit t))
    (right : Γ ⊢[PRAAx] distanceBounded (sectionSample g p P M a y) (qmul (halfPhase p P a) v) G (unit t)) :
    Γ ⊢[PRAAx] distanceBounded u v (error F G F₀ G₀ U B D) (unit t) := by
  let s := clock M A Bf Bg U t
  let u' := qmul (halfPhase p P a) u
  let v' := qmul (halfPhase p P a) v
  let E := cost A Bf Bg U
  let R := pointCharge F G U+(C*D)*pointCharge F₀ G₀ U
  have cap := bounded_product_one_right (le_refl one) (half_bound p P a hP) capV
  have coeff := dephased_rows f g p P M x y c A Bf Bg U s hP hM small hp scale capsF capsG fourier
  have mid := normalized_point (dephaseBody f) (dephaseBody g) p P M a (dephaseData p P x) (dephaseData p P y)
    c E (C*Bf) (C*Bg) U t F G F₀ G₀ u' v' (C*D) hP hM small ha hp hc (qmul_canonical _ _) scale cap
    (dephased_bound f p P x Bf hP capsF) (dephased_bound g p P y Bg hP capsG) coeff originL originR left right
  have fine : Γ ⊢[PRAAx] le t s := le_add_right _ _
  have early := le_trans (add_le_add_right _ fine) hp
  exact compare_points p P a t u v R B D hP early hu hv capU capV mid

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFiniteFourierUniqueness
