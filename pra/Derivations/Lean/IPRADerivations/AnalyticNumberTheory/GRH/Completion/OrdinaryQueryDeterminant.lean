import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySignedModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantNormTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantDimensions

/-! Each generated model can use either a direct determinant product or one corrected rational norm at the same explicit dimensions. A single cutoff suffices. In the direct case the exponent can be chosen up to two loss units per retained dimension above the scheduled price. -/

set_option autoImplicit false
set_option maxHeartbeats 2540000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open TerminalDeterminantProduct (rank width steps test dimensions at_level_ten normTest scalar_of_norm_ten
  priceAtLevel increased le_increased testAt at_level_price)

variable {Γ : List (Fm PTm 1)}

inductive DeterminantWitness where
  | direct
  | norm (correction : ZB) (rational power : PTm 1)

def DeterminantWitness.claim (w : DeterminantWitness) (r : Request) (t B k : PTm 1) :=
  let s := r.movingInputs
  let T := movingOrder t
  match w with
  | .direct => test s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k)
  | .norm R q S => normTest s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k) R q S

theorem DeterminantWitness.scalar_ten (w : DeterminantWitness) (r : Request) (t B k : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [w.claim r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx]
      scalarAtCutoff r.movingInputs (movingOrder t) B := by
  let s := r.movingInputs
  let T := movingOrder t
  have right := query_right_modulus r
  have src := r.supply_sources t
  have bounds := field_of_supply r t hN
  have win := (prime_of_supply r t B hN).andE₂.andE₂.andE₂
  have level : [r.supplyGuard t] ⊢[PRAAx] r.supplyGuard t := Prf.hyp0
  have pos : [w.claim r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx] le one B :=
    Prf.hyp2
  ipra_rcases dimensions s T B k src.wk.wk.wk (r.supply_large t).wk.wk.wk pos Prf.hyp1 as
    ⟨hr,fit,frac,count⟩
  have lohi := Prf.andI bounds.andE₁ bounds.andE₂.andE₁
  cases w with
  | direct =>
    exact at_level_ten s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k)
      (query_modulus r) right src.wk.wk.wk level.andE₂.andE₂.wk.wk.wk level.andE₂.andE₁.wk.wk.wk
      pos lohi.wk.wk.wk win.wk.wk.wk hr fit frac count Prf.hyp0
  | norm R q S =>
    exact scalar_of_norm_ten s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k) R q S
      (query_modulus r) right src.wk.wk.wk level.andE₂.andE₂.wk.wk.wk level.andE₂.andE₁.wk.wk.wk
      pos lohi.wk.wk.wk win.wk.wk.wk hr fit frac count Prf.hyp0

theorem DeterminantWitness.scalar (w : DeterminantWitness) (r : Request) (t B k : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [w.claim r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx]
      scalarAtCutoff11 r.movingInputs (movingOrder t) B := by
  exact ScalarElevenCofinal.scalar11_of_scalar r.movingInputs (movingOrder t) B
    (DeterminantWitness.scalar_ten w r t B k hN)

/-- Either determinant witness pays the signed comparison on every
scheduled mesh, even if its observation floors are chosen afterwards. -/
theorem DeterminantWitness.signed_mesh (w : DeterminantWitness) (r : Request) (t B k M₀ L₀ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [w.claim r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx]
      signedMeshTest r.movingInputs (movingOrder t) B M₀ L₀ :=
  signed_mesh_of_scalar r.movingInputs (movingOrder t) B M₀ L₀ (query_right_modulus r)
    (r.supply_sources t).wk.wk.wk (r.supply_large t).wk.wk.wk Prf.hyp2 (w.scalar_ten r t B k hN)

def determinantWitnesses (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    ∃ B k : PTm 1, le one B ∈ theory M x ∧ le one k ∈ theory M x ∧
      ∃ w : DeterminantWitness, w.claim r r.tailOrder B k ∈ theory M x

theorem signed_models_of_witnesses (y : PTm 1) (h : determinantWitnesses y) : signedPrimeModels y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  obtain ⟨B,k,hB,hk,w,bound⟩ := h M x gen dom guard
  refine ⟨B,zero,zero,hB,?_⟩
  ipra_derive [bound,hk,hB,supply := dom.ordinary_supply y]
  exact w.signed_mesh r r.tailOrder B k zero zero (le_add_left _ _)

theorem scalar_models_of_witnesses (y : PTm 1) (h : determinantWitnesses y) : scalarModels y :=
  scalar_models_of_signed y (signed_models_of_witnesses y h)

/-- A single family of determinant witnesses suffices. The second
contour cut comes from the same assertion at a doubled input. -/
theorem rh_of_determinant_at_cutoff (h : determinantWitnesses cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_at_cutoff (scalar_models_of_witnesses cutoff h)

theorem rh_of_determinant_witnesses (first : determinantWitnesses cutoff)
    (second : determinantWitnesses (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_models (scalar_models_of_witnesses _ first) (scalar_models_of_witnesses _ second)


def determinantTest := DeterminantWitness.direct.claim

theorem scalar_of_determinant (r : Request) (t B k : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [determinantTest r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx]
      scalarAtCutoff11 r.movingInputs (movingOrder t) B :=
  DeterminantWitness.direct.scalar r t B k hN

def determinantProducts (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    ∃ B k : PTm 1, le one B ∈ theory M x ∧ le one k ∈ theory M x ∧
      determinantTest r r.tailOrder B k ∈ theory M x

/-- The exponent used for the product ceiling may be chosen independently
of the mesh up to two loss units per retained dimension. -/
def productWithin (r : Request) (t B k : PTm 1) (z : ZT 1) :=
  let s := r.movingInputs
  let T := movingOrder t
  let I := fieldDiscriminant s
  let R := rank s T B k
  let u := priceAtLevel s T B I R (width s T B k) (steps s T B k)
  testAt s T B I R z ⋏ zle z (increased s T B R u 2)

theorem scalar_of_product_within (r : Request) (t B k : PTm 1) (z : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [productWithin r t B k z,le one k,le one B,r.supplyGuard t] ⊢[PRAAx]
      scalarAtCutoff11 r.movingInputs (movingOrder t) B := by
  let s := r.movingInputs
  let T := movingOrder t
  have right := query_right_modulus r
  have src := r.supply_sources t
  have bounds := field_of_supply r t hN
  have win := (prime_of_supply r t B hN).andE₂.andE₂.andE₂
  have level : [r.supplyGuard t] ⊢[PRAAx] r.supplyGuard t := Prf.hyp0
  have pos : [productWithin r t B k z,le one k,le one B,r.supplyGuard t] ⊢[PRAAx] le one B :=
    Prf.hyp2
  ipra_rcases dimensions s T B k src.wk.wk.wk (r.supply_large t).wk.wk.wk pos Prf.hyp1 as
    ⟨hr,fit,frac,count⟩
  have lohi := Prf.andI bounds.andE₁ bounds.andE₂.andE₁
  exact at_level_price s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k) z 2
    (query_modulus r) right src.wk.wk.wk level.andE₂.andE₂.wk.wk.wk level.andE₂.andE₁.wk.wk.wk
    pos lohi.wk.wk.wk win.wk.wk.wk hr fit frac count Prf.hyp0.andE₁ Prf.hyp0.andE₂

def pricedProducts (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    r.cofinalGuard r.tailOrder ∈ theory M x →
    ∃ (B k : PTm 1) (z : ZT 1), le one B ∈ theory M x ∧ le one k ∈ theory M x ∧
      productWithin r r.tailOrder B k z ∈ theory M x

/-- The previous direct product is a special case. No monotonicity of the
rational exponential approximations is required. -/
theorem priced_of_products (y : PTm 1) (h : determinantProducts y) : pricedProducts y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let T := movingOrder r.tailOrder
  obtain ⟨B,k,hB,hk,bound⟩ := h M x gen dom guard
  let R := rank s T B k
  let u := priceAtLevel s T B (fieldDiscriminant s) R (width s T B k) (steps s T B k)
  refine ⟨B,k,u,hB,hk,?_⟩
  ipra_derive [bound]
  exact .andI bound (le_increased s T B R u 2)

theorem scalar_models_of_priced (y : PTm 1) (h : pricedProducts y) : scalarModels y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  obtain ⟨B,k,z,hB,hk,bound⟩ := h M x gen dom guard
  refine ⟨B,hB,?_⟩
  change scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) B ∈ theory M x
  ipra_derive [bound,hk,hB,supply := dom.ordinary_supply y]
  exact scalar_of_product_within r r.tailOrder B k z (le_add_left _ _)

theorem rh_of_priced_products_at_cutoff (h : pricedProducts cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_at_cutoff (scalar_models_of_priced cutoff h)

#print axioms scalar_of_product_within
#print axioms priced_of_products
#print axioms scalar_models_of_priced
#print axioms rh_of_priced_products_at_cutoff

theorem scalar_models_of_products (y : PTm 1) (h : determinantProducts y) : scalarModels y :=
  scalar_models_of_priced y (priced_of_products y h)

theorem rh_of_determinant_products (first : determinantProducts cutoff)
    (second : determinantProducts (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_models (scalar_models_of_products _ first) (scalar_models_of_products _ second)

#print axioms DeterminantWitness.scalar_ten
#print axioms DeterminantWitness.scalar
#print axioms DeterminantWitness.signed_mesh
#print axioms signed_models_of_witnesses
#print axioms scalar_models_of_witnesses
#print axioms rh_of_determinant_at_cutoff
#print axioms rh_of_determinant_witnesses
#print axioms scalar_of_determinant
#print axioms scalar_models_of_products
#print axioms rh_of_determinant_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
