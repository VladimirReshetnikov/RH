import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchBranchReserve

/-! Bound the stored modulus-one center on the same harmonic
denominator as the actual weight-base logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCentre

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderChosenCenterFloor (center_floor_le_chosen)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderPairScale (pair_scale_guards windowThreshold)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformCenterCap (cap center_column_bound)
open SignedGammaGeometricMoments (tailCoefficient)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCenteredMesh (centreAt centre_at)
open TerminalGainCofinalSource (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem log_scale (a b M L : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 4) a) (hM : Γ ⊢[PRAAx] le one M)
    (large : Γ ⊢[PRAAx] le (pw two (pw a two)) b)
    (paid : Γ ⊢[PRAAx] le (M*b) (fact L)) :
    Γ ⊢[PRAAx] le (a*fact L) (logNum M (fact L) b) := by
  have lower := (cutoff_log_dyadic_bounds M (fact L) b (pw a two) (succ (blog b)) hM large
    (le_of_lt (lt_blog_all b))).andE₁
  have square : Γ ⊢[PRAAx] le (two*a+two) (pw a two) := by
    have four := mul_le_mul_right a ha
    exact le_congr (.eqRefl _) (Common.pw_two a).eqSymm (by ipra_le! with [ha,four])
  have mesh := le_trans (mul_le_mul_left M large) paid
  exact Common.mul_cancel_le Common.one_le_two (by
    ipra_le! with [mul_le_mul_right (fact L) square,lower,mul_le_mul_left two mesh])

private theorem below_threshold (q m d J K : PTm n) :
    Γ ⊢[PRAAx] le (cap m d J) (windowThreshold q m d J K) := by
  have hT : Γ ⊢[PRAAx] le one (tailCoefficient K) := by ipra_pos using [tailCoefficient]
  let S := num 17+cap q d J+cap m d J
  have p : Γ ⊢[PRAAx] le one (num 18*tailCoefficient K) := by ipra_pos [hT]
  have grow := mul_le_mul_left (two*S) p
  ipra_le! with [grow] using [S,windowThreshold]

private theorem rescale (H L cp cn a : PTm n)
    (later : Γ ⊢[PRAAx] le H L)
    (h : Γ ⊢[PRAAx] le (cp+cn) (fact H*a)) :
    Γ ⊢[PRAAx] le (centreAt H L cp+centreAt H L cn) (fact L*a) := by
  let P := centreAt H L cp
  let N := centreAt H L cn
  have read : Γ ⊢[PRAAx] fact L*(cp+cn) ≐ fact H*(P+N) :=
    (mul_add _ _ _).eqTrans ((congrAdd (centre_at H L cp later) (centre_at H L cn later)).eqTrans
      (mul_add _ _ _).eqSymm)
  exact Common.mul_cancel_le (OrderTactics.factF_one_le H zero)
    (le_congr read (by ipra_ring) (mul_le_mul_left (fact L) h))

variable {Δ : List (Fm PTm 1)}

private theorem at_variable (f : PTm 1) : scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt,η,Syn.subst_id]

private theorem stored (s : Inputs) (q : PTm 1)
    (src : Δ ⊢[PRAAx] source q s.twist)
    (ha : Δ ⊢[PRAAx] le one s.geometry.scale)
    (hQ : Δ ⊢[PRAAx] le one (fineDenominator s)) :
    let f := originalSource s q
    Δ ⊢[PRAAx] le (scalarAt f.centerPos (var 0)+scalarAt f.centerNeg (var 0))
      (fact (harmonicHorizon s)*cap q s.twist s.length) := by
  intro f
  let a := s.geometry.scale
  let Q := fineDenominator s
  let K := (orderedGrid s).order
  let t := centerStage s q
  let z := center t q s.twist s.length (table q s.twist)
  have read : Δ ⊢[PRAAx] scalarAt z (var 0) ≐ center t q s.twist s.length (table q s.twist) := by
    rw [at_variable]
    exact .eqRefl _
  have cap := center_column_bound (configuredSource s q) z (var 0) q s.twist s.length t src
    (center_floor_le_chosen q s.length a Q K ha hQ) read
  dsimp only at cap
  simp only [at_variable] at cap ⊢
  exact cap

/-- At the cofinal gain mesh the two halves of the literal right
center together cost at most one logarithm of the weight base. -/
theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (fit : Δ ⊢[PRAAx] le (M*(data s x t B P).base) L)
    (later : Δ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L) :
    let config := atNear s x t
    let H := harmonicHorizon config
    let g := originalSource config config.rightModulus
    Δ ⊢[PRAAx] le (centreAt H L (scalarAt g.centerPos (var 0))+centreAt H L (scalarAt g.centerNeg (var 0)))
      (logNum M (fact L) (data s x t B P).base) := by
  intro config H g
  let z := data s x t B P
  let a := config.geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  let N := z.far
  let q := config.leftModulus
  let m := config.rightModulus
  let d := config.twist
  let J := config.length
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have guards := cofinal_guards s x t baseLarge
  have scale := pair_scale_guards q m d J config.exponent a guards.andE₂.andE₁
  have cfd := cofinal_cutoff_bounds s x t srcF srcG large
  have a₄ : Δ ⊢[PRAAx] le (num 4) a := le_trans (by ipra_le!) cfd.andE₁
  have a₁ : Δ ⊢[PRAAx] le one a := le_trans (by ipra_le!) a₄
  have hQ := (fine_clock_paid config a₁).andE₁
  have center := stored config m srcG a₁ hQ
  have small := le_trans (below_threshold q m d J _) (le_of_lt scale.andE₂.andE₂.andE₁)
  have bound := rescale H L (scalarAt g.centerPos (var 0)) (scalarAt g.centerNeg (var 0))
    (cap m d J) later center
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have separated := selected_scale_separation s x t u c a B srcF srcG baseLarge ratio.andE₁
    (le_refl a) ratio.andE₂ hB
  have bWide := le_trans cfd.andE₂.andE₂.andE₂.andE₁
    (le_trans (le_base_pw (Common.one_le_succ (num 999999))) separated.andE₂.andE₂.andE₁)
  have log := log_scale a z.base M L a₄ hM bWide
    (le_trans fit (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  exact le_trans bound (le_trans (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right (fact L) small)) log)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchCentre
