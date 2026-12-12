import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleHarmonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrimeShare

/-! The clipped prime numerator is bounded by its harmonic mass
times the node numerator. This gives a logarithmic, mesh-independent
factor on every normalized prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open DecayScheduleHarmonic (harmonic_mass_le_cutoff)
open EndpointDecayHarmonic (coefficient_at)
open EndpointDecayQuadrature (harmonicBody harmonicMass harmonic_at)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderMellinPrimeRows
  (sourceMass source_mass_positive panelMass normalizedPrefix pad_numerator)
open PrimeRemainderRationalCutoffMonotonicity (numerator body_at subst_parameters)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

theorem clipped (N a b x : PTm n) :
    Γ ⊢[PRAAx] le (numerator (arithmeticCoefficient g.source) (succ N) a b x)
      (a*ap2 (sumF (harmonicBody g)) N x) := by
  unfold numerator
  ipra_induct N using [subst_parameters]
  · ipra_rw [sum_succ,sum_zero,body_at]
    rw [coefficient_at]
    ipra_rw [FactorialLambda.lam_zero wt]
    ipra_le!
  · ipra_step [ih]
    ipra_scope i sh Δ shifting [a,b,x]
    have read : Δ ⊢[PRAAx] inst2 (harmonicBody g) i x' ≐ inst2 (arithmeticCoefficient g.source) (succ i) x' := by
      rw [harmonic_at]
      exact .eqRefl _
    ipra_rw [sum_succ,sum_succ (harmonicBody g),body_at,read]
    exact le_congr (congrAdd (.eqRefl _) (one_mul _).eqSymm) (mul_add _ _ _).eqSymm
      (add_le_add₂ ih (le_congr (.eqRefl _) (mul_comm _ _)
        (mul_le_mul_left (inst2 (arithmeticCoefficient g.source) (succ i) x')
          (Common.monus_le_self a' (b'*succ i)))))

def height (x L : PTm n) : Fm PTm n :=
  let N := scalarAt g.source.cutoff x
  let M := scalarAt g.source.mesh x
  le one N ⋏ le one M ⋏ le (M*pw two (two*(two*N))) (scalarAt g.source.horizon x) ⋏ le N (unit L)

ipra_subst height [subst_scalarAt]

theorem bound (a b k x L : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] le k (scalarAt g.source.cutoff x))
    (endpt : Γ ⊢[PRAAx] le a (b*k)) (budget : Γ ⊢[PRAAx] height g x L) :
    Γ ⊢[PRAAx] bounded (normalizedPrefix g.source a b k x) (two*(L+num 4)) b := by
  let N := scalarAt g.source.cutoff x
  unfold height at budget
  ipra_rcases budget as ⟨hN,hM,hH,hL⟩
  have enough : Γ ⊢[PRAAx] le N (pw two (two*(two*N))) :=
    le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow _)
  have mass := harmonic_mass_le_cutoff g L x hN hM (le_trans (mul_le_mul_left _ enough) hH) hH hL
  have total := le_trans (clipped g N a b x) (mul_le_mul_left a mass)
  have cost := le_congr (pad_numerator (arithmeticCoefficient g.source) k N a b x hk endpt) (.eqRefl _) total
  have den : Γ ⊢[PRAAx] le one (panelMass g.source a b x) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (source_mass_positive _ _) ha) hb
  exact bounded_radius_mono _ _ _ _ _ den hb
    (le_congr (.eqRefl _) (by unfold panelMass; ipra_ring) (mul_le_mul_right b cost))
    (radius_bounded _ _ den)

#print axioms clipped
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialMass
