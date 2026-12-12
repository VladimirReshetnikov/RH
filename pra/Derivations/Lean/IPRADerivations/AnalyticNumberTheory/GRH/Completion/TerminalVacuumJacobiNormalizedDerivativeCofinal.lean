import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFullCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginApartUniform
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDerivativeBound

/-! Cofinal origin-normalized Fourier derivatives. Their first-moment
series and the nonvanishing origin can independently choose later
truncations and native observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedDerivativeCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameArithmetic (product_distance)
open GaussianNameReciprocal (inverse_distance inverse_bound)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (qmul)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiDerivativeCofinal (head_positive)
open TerminalVacuumJacobiDerivativeBound (cap uniform_bound)
open TerminalVacuumJacobiNormalizedLaw (scale)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginApartUniform (apart_at cap_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseCap (d : PTm n) := TerminalVacuumJacobiOriginApartUniform.cap d
def cost (d B : PTm n) :=
  num 3*(inverseCap d+(inverseCap d*inverseCap d)*cap B)

def derivative (p q g t r N d H K L : PTm n) (a b : ZT n) :=
  let c := numerator d r
  let e := denominator r
  qmul (scale g t c e L) (derivativeWindow p q N c e H r K a b)

def ready (p q g t r N d H B K L E : PTm n) : Fm PTm n :=
  let F := cost d B*E
  TerminalVacuumJacobiDerivativeCofinal.ready p q r N d H B K F ⋏
    TerminalVacuumJacobiFullCofinal.ready g t r one d (succ L) F ⋏
    le (phaseFloor n) g ⋏ le (gaussianClock (numerator d r) (denominator r) L) (unit t)

theorem cost_positive (d B : PTm n) : Γ ⊢[PRAAx] le one (cost d B) :=
  Common.one_le_mul _ _ (by ipra_le!) (le_trans (cap_positive d) (le_add_right _ _))

/-- The actual origin-normalized derivatives differ by at most one
requested accuracy unit at independently paid observations. -/
theorem cofinal (p p' q q' g g' t t' r r' N d H B K K' L L' E x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B)) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] ready p q g t r N d H B K L E)
    (h' : Γ ⊢[PRAAx] ready p' q' g' t' r' N d H B K' L' E) :
    Γ ⊢[PRAAx] distanceBounded
      (derivative p q g t r N d H K L a b)
      (derivative p' q' g' t' r' N d H K' L' a b) one E := by
  let F := cost d B*E
  let R := inverseCap d
  let z := normalizer g t (numerator d r) (denominator r) (succ L)
  let z' := normalizer g' t' (numerator d r') (denominator r') (succ L')
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_mul _ _ (cost_positive d B) hE
  have hR : Γ ⊢[PRAAx] le one R := cap_positive d
  ipra_obtain ⟨row,base,phase,gauss⟩ := h
  ipra_obtain ⟨row',base',phase',gauss'⟩ := h'
  have raw := TerminalVacuumJacobiDerivativeCofinal.cofinal p p' q q' r r' N d H B K K' F x a b hN hd band hF row row'
  have orig := TerminalVacuumJacobiFullCofinal.cofinal g g' t t' r r' one d (succ L) (succ L') F x
    (ZT.ofNat zero) (ZT.ofNat zero) (le_refl one) hd hF base base'
  have ap := apart_at d r g t L hd phase gauss
  have ap' := apart_at d r' g' t' L' hd phase' gauss'
  have inv := inverse_distance z z' R (num 3) F hR hF ap ap' orig
  have invBound := inverse_bound z' R hR ap'
  have cRange := coefficient_range d r hd
  have cd : Γ ⊢[PRAAx] le (denominator r) (numerator d r) :=
    le_trans (by ipra_le!) cRange.andE₂.andE₁
  have norm := uniform_bound p q N (numerator d r) (denominator r) H r B K a b hN cRange.andE₁ cd band
    (le_trans (head_positive B F) row.andE₁) row.andE₂.andE₂.andE₂.andE₂
  have quotient := product_distance _ _ _ _ _ _ _ _ _ hF inv raw norm invBound
  have paid : Γ ⊢[PRAAx] le ((R*R*num 3*cap B+R*num 3)*E) (one*F) := by
    unfold F cost
    ipra_le!
  exact distance_radius_mono _ _ _ _ _ _ hF hE paid quotient

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedDerivativeCofinal
