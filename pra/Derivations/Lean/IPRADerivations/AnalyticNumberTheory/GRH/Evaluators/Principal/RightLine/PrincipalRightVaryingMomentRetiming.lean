import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingConvolutionEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerObservationRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback

/-! Compare the original finite principal Euler moments at independent
later harmonic, root and phase clocks on a fixed positive cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingMomentRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bounded_product_one)
open GaussianRationalPowerDifference (budget subst_budget power_distance_bound bounded_power_integer distance_refl_zero)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_same distance_radius_mono_den)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianNameArithmetic (product_distance)
open ComplexPhase (logSample)
open PrincipalTaylorCommonHead (unitSample)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalRightVaryingConvolution (data subst_data eulerOrderBody weighted_euler_body_at)
open PrincipalRightVaryingConvolutionEstimate (principal_row_bound)
open RetainedVaryingEulerLogCutoff (orderData subst_orderData)
open RetainedPrimePowerCoefficients (base indicator indicator_support)
open RetainedPrimePowerObservationRetiming (log_later)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedEulerWeightedProduct (logWeight)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open PrimeRemainderEulerWeightReadback (natural_congr natural_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retimes (s l l' K K' p p' : PTm n) : Fm PTm n :=
  (le s l ⋏ le l l') ⋏ (le s K ⋏ le K K') ⋏ (le s p ⋏ le p p')

ipra_subst retimes [subst_le]

private theorem dirichlet_later (q K K' p p' a b u v den N s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hSK : Γ ⊢[PRAAx] le s K) (hK : Γ ⊢[PRAAx] le K K')
    (hSP : Γ ⊢[PRAAx] le s p) (hp : Γ ⊢[PRAAx] le p p') :
    Γ ⊢[PRAAx] distanceBounded (unitDirichletRow q K' p' N a b u v den)
      (unitDirichletRow q K p N a b u v den) (num 4) (unit s) := by
  have hS := unit_positive (Γ := Γ) s
  have root := distance_radius_mono_den hS (unit_monotone hSK)
    (RawCharacterWeightPrecision.weighted_phase_later K K' p a b u v den N hb hK (.andI hN hden))
  have phase := distance_radius_mono_den hS (unit_monotone hSP)
    (RawCharacterPrecision.weighted_phase_later K' p p' a b u v den N hN hp)
  have both := distance_triangle_same _ _ _ _ _ _ hS phase root
  have mask : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one hS mask both)

private theorem log_weight_later (l l' N s : PTm n)
    (hSl : Γ ⊢[PRAAx] le s l) (hl : Γ ⊢[PRAAx] le l l') :
    Γ ⊢[PRAAx] distanceBounded (logWeight l' N) (logWeight l N) two (unit s) := by
  let I := indicator N
  have hS := unit_positive (Γ := Γ) s
  have cases : Γ ⊢[PRAAx] (I ≐ zero) ⋎ (I ≐ one) := by
    unfold I indicator
    exact Foundations.BoundedSyntax.bit_cases _ _
  refine cases.orE ?_ ?_
  · let Δ := (I ≐ zero)::Γ
    have z : Δ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint I ≐ qzero :=
      (natural_congr Prf.hyp0).eqTrans natural_zero
    have read (j : PTm n) : Δ ⊢[PRAAx] logWeight j N ≐ qzero :=
      (qmul_congr z (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact distance_radius_mono_same hS.wk (zero_le _)
      (distance_congr (read l').eqSymm (read l).eqSymm (.eqRefl _) (.eqRefl _)
        (distance_refl_zero qzero (unit s) hS.wk))
  · let Δ := (I ≐ one)::Γ
    have on : Δ ⊢[PRAAx] I ≐ one := Prf.hyp0
    have hb : Δ ⊢[PRAAx] le one (base N) :=
      le_trans Common.one_le_two (indicator_support N on).andE₁.andE₁
    have mask : Δ ⊢[PRAAx] bounded (StandardGaussianFiniteFolds.naturalPoint I) one one :=
      bounded_radius_mono_one (le_congr on.eqSymm (.eqRefl one) (le_refl _))
        (CharacterPiRadius.natural_point_bounded I)
    have near := distance_radius_mono_den hS.wk (unit_monotone hSl.wk) (log_later (base N) l l' hb hl.wk)
    exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
      (distance_mul_left_one hS.wk mask near)

def rowBudget (B k : PTm n) : PTm n :=
  budget B two k*(B*num 3)+pw B k*(two*num 3+B*num 4)

ipra_subst rowBudget [subst_budget,pw,subst_ap2,two,one,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

theorem weighted_euler_row_later (q l l' K K' p p' a b u v den N B k s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le N (unit B))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] retimes s l l' K K' p p') :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power (logSample l' N) k) (qmul (logWeight l' N) (unitDirichletRow q K' p' N a b u v den)))
      (qmul (power (logSample l N) k) (qmul (logWeight l N) (unitDirichletRow q K p N a b u v den)))
      (rowBudget B k) (unit s) := by
  let A := unitDirichletRow q K p N a b u v den
  let A' := unitDirichletRow q K' p' N a b u v den
  have hS := unit_positive (Γ := Γ) s
  have near := dirichlet_later q K K' p p' a b u v den N s hN hb hden
    hc.andE₂.andE₁.andE₁ hc.andE₂.andE₁.andE₂ hc.andE₂.andE₂.andE₁ hc.andE₂.andE₂.andE₂
  have hA' : Γ ⊢[PRAAx] bounded A' (num 3) one :=
    bounded_radius_mono_den (le_refl one) hN (principal_row_bound q K' p' a b u v den N hN hb ha hden)
  have hL := log_weight_bound l N B hB
  have hL' := log_weight_bound l' N B hB
  have val := product_distance _ _ _ _ _ _ _ _ _ hS
    (log_weight_later l l' N s hc.andE₁.andE₁ hc.andE₁.andE₂) near hA' hL
  have cap := bounded_product_one hL' hA'
  have logNear := distance_radius_mono_den hS (unit_monotone hc.andE₁.andE₁)
    (log_later N l l' hN hc.andE₁.andE₂)
  have logCap := log_sample_bounded l N B hN hB
  have powNear := power_distance_bound (logSample l' N) (logSample l N) B two (unit s) k hS
    (log_sample_bounded l' N B hN hB) logCap logNear
  exact product_distance _ _ _ _ _ _ _ _ _ hS powNear val cap (bounded_power_integer _ B k logCap)

def eulerPrefix (q l K p a b u v den N k : PTm n) : PTm n :=
  sum (shiftBody eulerOrderBody) N (orderData l k zero (data q l K p a b u v den))

ipra_subst eulerPrefix [GaussianRationalFiniteSum.subst_sum,subst_orderData,subst_data,PTm.subst_zero]

/-- Retiming a weighted principal Euler head costs only the fixed
starting cutoff, independently of a later terminal cutoff. -/
theorem prefix_later (q l l' K K' p p' a b u v den N B k s : PTm n)
    (hB : Γ ⊢[PRAAx] le N (unit B))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] retimes s l l' K K' p p') :
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q l' K' p' a b u v den N k)
      (eulerPrefix q l K p a b u v den N k) (N*rowBudget B k) (unit s) := by
  let x := orderData l' k zero (data q l' K' p' a b u v den)
  let y := orderData l k zero (data q l K p a b u v den)
  let f := shiftBody eulerOrderBody
  refine sum_distance f f N x y (rowBudget B k) (unit s) (unit_positive s) (.allI (.impI ?_))
  simp only [x,y,f,Syn.shift,subst_orderData,subst_data,subst_rowBudget,subst_unit,PTm.subst_zero]
  rw [inst2_shiftBody,inst2_shiftBody]
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N)::Γ.map Fm.shift
  have hB' : Δ ⊢[PRAAx] le (sh N) (unit (sh B)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift.wk
  have hc' : Δ ⊢[PRAAx] retimes (sh s) (sh l) (sh l') (sh K) (sh K') (sh p) (sh p') := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_retimes] using hc.shift.wk
  have near := weighted_euler_row_later (sh q) (sh l) (sh l') (sh K) (sh K') (sh p) (sh p') (sh a) (sh b)
    (sh u) (sh v) (sh den) (succ i) (sh B) (sh k) (sh s) (Common.one_le_succ i) (le_trans Prf.hyp0 hB')
    (Order.shift_one_le hb).wk (Order.shift_le ha).wk (Order.shift_one_le hden).wk hc'
  exact distance_congr
    (weighted_euler_body_at (sh q) (sh l') (sh K') (sh p') (sh a) (sh b) (sh u) (sh v) (sh den)
      (sh k) zero (succ i)).eqSymm
    (weighted_euler_body_at (sh q) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
      (sh k) zero (succ i)).eqSymm
    (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightVaryingMomentRetiming
