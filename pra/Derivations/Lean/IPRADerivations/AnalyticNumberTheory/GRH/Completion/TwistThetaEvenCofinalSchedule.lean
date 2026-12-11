import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenCofinalRows

/-! An even Fourier schedule with independent floors for the spatial
height, Gaussian observation and phase. The two retained heads and
the square-root snapshot precede these choices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianEvenMomentWholeLine (endpoints_cofinal)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaEvenCofinalPrefix (accuracyFloor)
open TwistThetaEvenCofinalRows (comparisons rows)
open TwistThetaEvenFejerCofinal (precision)
open TwistThetaFejerCofinalInputs (head modes)
open TwistThetaFejerGaussianGridFunding (grid_funded_at)
open TwistThetaFrozenGaussianTails (spatial_parameter_ratio)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddReciprocalPayment (charge)
open TwistThetaOrdinaryOddSpatialFunding (coefficient_guards)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaPeriodizedCofinalFourier (grid phaseClock piClock panelMultiplier ratioCap)
open TwistThetaPeriodizedCofinalModels (evaluationClock sampleCount endpoint)
open TwistThetaPeriodizedSpatialPayment (late_clock)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blocks (t P L N c d : PTm n) : PTm n := modes t c d+N+two*N*N*cap P L*unit t

private theorem blocks_funded (t P L N c d : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    let j := blocks t P L N c d
    let J := P*j
    Γ ⊢[PRAAx] le one j ⋏ le N J ⋏ le (two*N*N*cap P L*unit t) J ⋏ le (modes t c d) J := by
  intro j J
  have whole : Γ ⊢[PRAAx] le j J := le_congr (one_mul j) (.eqRefl _) (mul_le_mul_right j hP)
  have first : Γ ⊢[PRAAx] le (modes t c d) j := le_trans (le_add_right _ _) (le_add_right _ _)
  exact .andI (le_trans (Common.one_le_succ _) first) (.andI
    (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) whole))
    (.andI (le_trans (le_add_left _ _) whole) (le_trans first whole)))

def accuracy (t J d S R W : PTm n) : PTm n := accuracyFloor t J d+(S+R+binaryLength W)

def phase (t a J c d z E : PTm n) : PTm n :=
  E+RetainedCharacterDyadicRadius.phaseClock zero+phasePrecisionFloor (phaseClock a J c d)+
    precision t (sampleCount a J c d z) J c d

private theorem funded (t J c d z S R W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] le one J) :
    let a := accuracy t J d S R W
    let g := grid a J c d z
    Γ ⊢[PRAAx] le S g.height ⋏ le R g.clock ⋏ le (two*c*(g.height*g.height)) (unit g.clock) ⋏
      le W (unit g.cutoff) ⋏ le W (unit (piClock a J c d z)) ⋏ le W (unit g.clock) := by
  intro a g
  let Q := phaseClock a J c d
  let M := panelMultiplier a J c d
  have supply : Γ ⊢[PRAAx] le (S+R+binaryLength W) a := le_add_left _ _
  have late : Γ ⊢[PRAAx] le (S+R) a := le_trans (le_add_right _ _) supply
  have cost := le_trans (binary_length_correct (Γ := Γ) W).andE₁
    (unit_monotone (le_trans (le_add_left _ _) supply))
  have fund : Γ ⊢[PRAAx] le (head t d+num 28*head t d*unit t) a :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  ipra_rcases grid_funded_at t a J (head t d) c d (piClock a J c d z) M
    hJ (Common.one_le_succ _) hd fund (le_refl _) as ⟨⟨_, hour, _⟩, _, panels⟩
  have first : Γ ⊢[PRAAx] le a (exponent (num 24) a) := le_add_right _ _
  have cut : Γ ⊢[PRAAx] le a g.cutoff := le_trans first
    (le_trans (le_add_right _ (exponent (num 18*ratioCap J) (g.residual+num 3))) (le_add_right _ _))
  have height := le_trans cut (endpoints_cofinal g.cutoff zero c d hd).andE₂
  have start : Γ ⊢[PRAAx] le a Q := le_add_right _ _
  have pi : Γ ⊢[PRAAx] le a (piClock a J c d z) := le_trans start (le_add_right _ _)
  have clock := le_trans start (late_clock a Q g.phaseRadius c g.width g.height (ratioCap J) g.clock panels)
  exact .andI (le_trans (le_add_right _ _) (le_trans late height))
    (.andI (le_trans (le_add_left _ _) (le_trans late clock)) (.andI hour
      (.andI (le_trans cost (unit_monotone cut)) (.andI (le_trans cost (unit_monotone pi))
        (le_trans cost (unit_monotone clock))))))

/-- Read all residues at the chosen fixed spatial head S and reciprocal
head N. The phase and Gaussian observations can be taken arbitrarily late. -/
theorem fixed_rows (P U V z t L N h S R E : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (L*(P*U)))
    (hL : Γ ⊢[PRAAx] le one L) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (tail : Γ ⊢[PRAAx] le (cap P L*unit t) N)
    (reserve : Γ ⊢[PRAAx] le (num 16*(L*L)*unit t) S)
    (root : Γ ⊢[PRAAx] le (charge t N V z L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V z L) (unit h)) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let J := P*blocks t P L N c d
    let a := accuracy t J d S R (charge t N V z L)
    let m := evaluationClock a J c d z
    let l := phase t a J c d z E
    Γ ⊢[PRAAx] le R m ⋏ le E l ⋏ comparisons m c d P S l N U V m z (num 14) (unit t) := by
  intro c d J a m l
  let j := blocks t P L N c d
  let K := endpoint a J c d z
  ipra_rcases coefficient_guards h P U V hP hU (le_trans hU time) as ⟨hc, hd⟩
  ipra_rcases blocks_funded t P L N c d hP as ⟨hj, before, early, hm⟩
  ipra_rcases funded t J c d z S R (charge t N V z L) hd (le_trans hN before)
    as ⟨height, late, hour, reference, pi, value⟩
  have roots : Γ ⊢[PRAAx] le (RetainedCharacterDyadicRadius.phaseClock zero) l :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have fourier : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock a J c d)) l :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have high := (rows P U V z t L N h j a l hP hU time back hL hN hj before tail early)
    hm (le_add_right _ _) roots fourier (le_add_left _ _) root snapshot reference pi value
  exact .andI late (.andI (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
    (TwistThetaEvenCofinalRows.reduce m c d P K S l N U V m z t L hP hc hd hS height
      (spatial_parameter_ratio h (P*U) V L back) reserve hour high))

#print axioms fixed_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaEvenCofinalSchedule
