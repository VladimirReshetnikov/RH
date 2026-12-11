import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerCofinalPrefix

/-! Lower bounds on the actual cofinal Fejér clocks. An earlier
fixed-head payment can be carried through the native schedule. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianCofinalClocks

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEvenMomentWholeLine (lowerDenominator upperEndpoint query)
open GaussianFastValueCut (exponent query_budget)
open GaussianFourierModeDecay (referenceCap)
open GaussianFourierCofinalTransform (Grid)
open TwistThetaFejerCofinalInputs (head accuracy modes)
open TwistThetaFejerCofinalPrefix (reciprocalHead tolerance)
open TwistThetaFejerCofinalSeam (gaussianGrid)
open TwistThetaPeriodizedCofinalFourier (grid piClock phaseClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem query_floor (r c d : PTm n) : Γ ⊢[PRAAx] le r (query r zero c d) := by
  change Γ ⊢[PRAAx] le r (succ r+upperEndpoint r zero c d+num 6)
  exact le_trans (le_succ_self _) (le_trans (le_add_right _ _) (le_add_right _ _))

theorem grid_clocks (t J c d x : PTm n) :
    let g := grid t J c d x
    Γ ⊢[PRAAx] le t g.cutoff ⋏ le t g.clock ⋏ le t (piClock t J c d x) := by
  intro g
  have ht : Γ ⊢[PRAAx] le t (exponent (num 24) t) := le_add_right _ _
  have hc : Γ ⊢[PRAAx] le t g.cutoff :=
    le_trans ht (le_trans (le_add_right _ _) (le_add_right _ _))
  have hl : Γ ⊢[PRAAx] le (query g.cutoff zero c d) g.clock := le_add_right _ _
  have hs : Γ ⊢[PRAAx] le t (phaseClock t J c d) := le_add_right _ _
  exact .andI hc (.andI (le_trans hc (le_trans (query_floor g.cutoff c d) hl))
    (le_trans hs (le_add_right _ _)))

theorem cofinal_clocks (t c d x : PTm n) :
    let a := tolerance t c d
    let J := modes a c d
    let g := gaussianGrid a c d x
    Γ ⊢[PRAAx] le t g.cutoff ⋏ le t g.clock ⋏ le t (piClock (accuracy a c d) J c d x) := by
  intro a J g
  have h₁ : Γ ⊢[PRAAx] le t a := le_add_right _ _
  have h₂ : Γ ⊢[PRAAx] le a (exponent (num 9*J) a) := le_add_right _ _
  have h₃ : Γ ⊢[PRAAx] le (exponent (num 9*J) a) (accuracy a c d) := le_add_left _ _
  have ht := le_trans h₁ (le_trans h₂ h₃)
  have clocks := grid_clocks (Γ := Γ) (accuracy a c d) J c d x
  exact .andI (le_trans ht clocks.andE₁)
    (.andI (le_trans ht clocks.andE₂.andE₁) (le_trans ht clocks.andE₂.andE₂))

theorem spatial_head_covers (t c d N x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le N (unit t)) :
    Γ ⊢[PRAAx] le (succ N) (gaussianGrid (tolerance t c d) c d x).height := by
  let a := tolerance t c d
  have later : Γ ⊢[PRAAx] le t a := le_add_right _ _
  have lower := le_trans hN (GaussianCompactRiemannName.dyadic_monotone _ _ later)
  have h : Γ ⊢[PRAAx] le N (num 32*d*unit a) := by
    ipra_le sl lower+𝔞 (unit a)*(32*sl hd+31)
  have lead : Γ ⊢[PRAAx] le (succ N) (head a d) := by
    unfold head
    ipra_le sl h
  exact le_trans lead (TwistThetaFejerGaussianGridFunding.grid_funded a c d x hd).andE₁.andE₂

theorem reciprocal_head_covers (t c d N : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (hN : Γ ⊢[PRAAx] le N (unit t)) :
    Γ ⊢[PRAAx] le N (reciprocalHead t c d) := by
  let H := referenceCap c d
  have hH : Γ ⊢[PRAAx] le one H := by
    exact GaussianRationalHorner.positive_product _ _ Common.one_le_two (GaussianNameBounds.U_positive _ _)
  have cap := GaussianRationalHorner.positive_product (Γ := Γ) c H hc hH
  have h : Γ ⊢[PRAAx] le N (num 16*c*H*unit t) := by
    have cost : Γ ⊢[PRAAx] le one (num 16*(c*H)) := by ipra_le 16*sl cap+15
    ipra_le sl hN+𝔞 (unit t)*sl cost
  exact le_trans h (le_succ_self _)

theorem reciprocal_head_funded (t c d : PTm n) :
    let a := tolerance t c d
    Γ ⊢[PRAAx] le (reciprocalHead t c d) (modes a c d) := by
  intro a
  let N := reciprocalHead t c d
  let H := TwistThetaFejerGaussianMean.headCost (referenceCap c d) N
  have hU := unit_positive (Γ := Γ) t
  have hcost : Γ ⊢[PRAAx] le ((N+N*H)*unit t) (unit a) := query_budget _ _
  have lead : Γ ⊢[PRAAx] le N ((N+N*H)*unit t) := by
    ipra_le 𝔞 N*sl hU+𝔞 N*𝔞 H*𝔞 (unit t)
  exact le_trans lead (le_trans hcost (TwistThetaFejerCofinalPrefix.modes_cover_units a c d))

#print axioms cofinal_clocks
#print axioms spatial_head_covers
#print axioms reciprocal_head_funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianCofinalClocks
