import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFullCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginApartUniform
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowBound

/-! A uniform Cauchy bound for the actual normalized CM Jacobi window.
All numerator and origin truncations and observations can advance
independently, and one discriminant-dependent budget pays inversion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameArithmetic (product_distance)
open GaussianNameReciprocal (inverse_distance inverse_bound)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCofinal (head_mono)
open TerminalVacuumJacobiNormalizedLaw (value)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (apart_at cap_positive)
open TerminalVacuumJacobiWindowBound (uniform_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseCap (d : PTm n) := TerminalVacuumJacobiOriginApartUniform.cap d
def windowCap : PTm n := TerminalVacuumJacobiWindowBound.cap

def cost (d : PTm n) :=
  num 3*(inverseCap d+(inverseCap d*inverseCap d)*windowCap)

def ready (p q g t r N d K L E : PTm n) : Fm PTm n :=
  let F := cost d*E
  TerminalVacuumJacobiFullCofinal.ready p q r N d K F ⋏
    TerminalVacuumJacobiFullCofinal.ready g t r one d (succ L) F ⋏
    le (phaseFloor n) g ⋏ le (gaussianClock (numerator d r) (denominator r) L) (unit t)

theorem cost_positive (d : PTm n) : Γ ⊢[PRAAx] le one (cost d) :=
  Common.one_le_mul _ _ (by ipra_le!) (le_trans (cap_positive d) (le_add_right _ _))

/-- The original quotients at independently paid numerator and origin
observations differ by at most the requested rational unit. -/
theorem cofinal (p p' q q' g g' t t' r r' N d K K' L L' E x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] ready p q g t r N d K L E)
    (h' : Γ ⊢[PRAAx] ready p' q' g' t' r' N d K' L' E) :
    Γ ⊢[PRAAx] distanceBounded
      (value p q g t N (numerator d r) (denominator r) K L a b)
      (value p' q' g' t' N (numerator d r') (denominator r') K' L' a b) one E := by
  let F := cost d*E
  let R := inverseCap d
  let z := normalizer g t (numerator d r) (denominator r) (succ L)
  let z' := normalizer g' t' (numerator d r') (denominator r') (succ L')
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_mul _ _ (cost_positive d) hE
  have hR : Γ ⊢[PRAAx] le one R := cap_positive d
  ipra_obtain ⟨row,base,phase,gauss⟩ := h
  ipra_obtain ⟨row',base',phase',gauss'⟩ := h'
  have raw := TerminalVacuumJacobiFullCofinal.cofinal p p' q q' r r' N d K K' F x a b hN hd hF row row'
  have orig := TerminalVacuumJacobiFullCofinal.cofinal g g' t t' r r' one d (succ L) (succ L') F x
    (ZT.ofNat zero) (ZT.ofNat zero) (le_refl one) hd hF base base'
  have ap := apart_at d r g t L hd phase gauss
  have ap' := apart_at d r' g' t' L' hd phase' gauss'
  have inv := inverse_distance z z' R (num 3) F hR hF ap ap' orig
  have invBound := inverse_bound z' R hR ap'
  have cRange := coefficient_range d r hd
  have cd : Γ ⊢[PRAAx] le (denominator r) (numerator d r) :=
    le_trans (by ipra_le!) cRange.andE₂.andE₁
  have norm := uniform_bound p q N (numerator d r) (denominator r) K a b hN cRange.andE₁ cd
    (le_trans (head_mono one F hF) row.andE₁) row.andE₂.andE₂.andE₂.andE₂
  have quotient := product_distance _ _ _ _ _ _ _ _ _ hF inv raw norm invBound
  have paid : Γ ⊢[PRAAx] le ((R*R*num 3*windowCap+R*num 3)*E) (one*F) := by
    unfold F cost
    ipra_le!
  exact distance_radius_mono _ _ _ _ _ _ hF hE paid quotient

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedCofinal
