import IPRADerivations.Algebra.DividedPowers.InertActionInputs
import IPRADerivations.Algebra.DividedPowers.QuadraticActionTransport

/-! # The inert criterion for a scalar parameter, from the quadratic packet

Let `p` be an odd prime, `x² + δ` rootless modulo `p`, and `c` a scalar. Over
the quadratic packet `(ℤ/p^k)[w]/(w² + δ)` consider the curve with the scalar
parameter `c` and the action of `w` on its translated coordinate: a series
`g` with `Y(w t) = g(Y)` through a length `n`.

`inert_scalar_inputs` assumes this action at two places: precision
`p^(e+e)` and length `e` for one `e ≥ 2p² + 2p`, and precision `p^(d+d)` and
length `d`. It derives, at the length `d`, every hypothesis of the action
form of the inert criterion (`inert_action_tests`) other than the theta data,
for the parameter `a = c·1` of the weighted packet:

* everything `inert_action_inputs` returns: the scalar `b` nonzero modulo
  `p`, the weighted packet with unit `−1/b`, its translated extension with
  the maps, the speed, the generator with its residue tests, and the action
  of `p`;
* the action of the speed on the translated coordinate over that extension.

The first action gives the vanishing on the reduced curve: it is transported
to the translated extension of the weighted packet with unit `−1` at
precision `p^(e+e)` (`quadratic_action_at`), where `weighted_reduced_vanish`
applies, and the reduction of a scalar does not depend on the precision
(`scalar_reduction`). The second is transported to the extension of the
packet of the criterion. The quadratic packet contains neither the
uniformizer nor `b`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open ModularArithmetic (primePowerInverse not_dvd_of_lt base_divides_power)
open ExponentialScales (inertDegree inert_degree)
open WordField (maximal)
open Coefficients
open TableRing
open OrdinaryRing

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] [PackedMonicCoefficients] in
/-- The reduction modulo `p` of the scalar vector `c·X⁰` does not depend on the modulus. -/
theorem scalar_reduction (p Q D c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hdiv : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] inst2 projectBody (coeffScale Q D c (basis Q D zero)) (pairT p D) ≐
      coeffScale p D c (basis p D zero) :=
  (coeff_map_scale projectBody Q D p D (pairT p D) c c _
    (project_scale_residues p Q D D c c (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hQ)
      hdiv (le_refl D) (.eqRefl _))).eqTrans
    (scalar_right_congr p D c ((project_body p D _).eqTrans (project_basis p Q D D zero hp hQ (le_refl D))))

/-- For a scalar parameter: the hypotheses of the inert criterion other than the theta data, from
the action of `w = √−δ` over the quadratic packet at two precisions. -/
theorem inert_scalar_inputs (p d e S s S₀ c δ g gE : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) (big : Γ ⊢[PRAAx] lt two p)
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] le (p * p + p * p + p + p) e)
    (symE : let q := pw p (e+e)
      let R₂ := weightedRoot q (pred q) δ
      Γ ⊢[PRAAx] jetRescale q two R₂ S₀ (succ e) (basis q two one)
          (translatedCoordinate p (e+e) two R₂ S₀ e (coeffScalar q two R₂ S₀ c)) ≐
        evalJet q two R₂ S₀ e (succ e)
          (translatedCoordinate p (e+e) two R₂ S₀ e (coeffScalar q two R₂ S₀ c)) gE)
    (symD : let q := pw p (d+d)
      let R₂ := weightedRoot q (pred q) δ
      Γ ⊢[PRAAx] jetRescale q two R₂ S₀ (succ d) (basis q two one)
          (translatedCoordinate p (d+d) two R₂ S₀ d (coeffScalar q two R₂ S₀ c)) ≐
        evalJet q two R₂ S₀ d (succ d)
          (translatedCoordinate p (d+d) two R₂ S₀ d (coeffScalar q two R₂ S₀ c)) g) :
    let D := inertDegree p
    let q := pw p (d+d)
    let a := coeffScale q D c (basis q D zero)
    let b := inertLeadingScalar p D a
    let j := primePowerInverse p (d+d) b
    let u := pred q * j
    let R := weightedRoot q p u
    let J := two * D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    let α := translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)
    let G := maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let cn := primePowerInverse p one (mixedNorm δ l m)
    let Z := mixedSpeed q J r s l m α
    let ξ := packedEvalData q J r s α two
    Γ ⊢[PRAAx] (neg (rem b p ≐ zero) ⋏
        (splitCoeffMap packedEvalBody evenRetraction q D R S J r s x y ⋏
          coeffLinear packedEvalBody evenRetraction q D R S J r s x y ⋏
          inverseNormResidue p (d+d) J r s Z cn (inverseNormError p (d+d) J r s Z cn) ⋏
          primitiveResidue p (d+d) J r s (coeffLift p (d+d) J r s Z) (pred (pw p two)) ⋏
          coeffMul q J r s (coeffUnit q J r s) α ≐ α ⋏
          coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ) ⋏
          le one l ⋏ le one m ⋏ neg (dvd p cn) ⋏ rem (cn * mixedNorm δ l m) p ≐ one) ⋏
        scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)) ⋏
      jetRescale q J r s (succ d) α (translatedCoordinate p (d+d) J r s d (inst2 packedEvalBody a x)) ≐
        evalJet q J r s d (succ d) (translatedCoordinate p (d+d) J r s d (inst2 packedEvalBody a x))
          (jetMap packedEvalBody (succ d) ξ g) := by
  intro D q a b j u R J r x y α G l m cn Z ξ
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have p2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ pos pos
  have hpe : Γ ⊢[PRAAx] le (p * p) e :=
    le_trans (le_trans (le_trans (le_add_right (p * p) (p * p)) (le_add_right _ p)) (le_add_right _ p)) he
  have he1 : Γ ⊢[PRAAx] le one e := le_trans p2 hpe
  have hD2 : Γ ⊢[PRAAx] le two D := inert_degree p h2
  have hD1 := le_trans Common.one_le_two hD2
  -- the auxiliary packet with unit `−1` at precision `p^(e+e)`
  have hkE : Γ ⊢[PRAAx] le one (e+e) := le_trans he1 (le_add_right e e)
  have hqE : Γ ⊢[PRAAx] le two (pw p (e+e)) := le_trans h2 (le_base_pw hkE)
  have qposE := le_trans Common.one_le_two hqE
  have hbE : Γ ⊢[PRAAx] neg (rem one p ≐ zero) := not_dvd_of_lt (le_refl one) h2
  have dataE := translated_inert_data p e S s one δ hp he1 odd hbE miss
  have splitE := dataE.andE₁
  have hαE := dataE.andE₂.andE₂.andE₁
  have sqαE := dataE.andE₂.andE₂.andE₂
  have hJ := splitE.andE₁
  have hrE := splitE.andE₂.andE₁
  have homE := splitE.andE₂.andE₂.andE₁
  have retE := splitE.andE₂.andE₂.andE₂.andE₁
  have scalE := splitE.andE₂.andE₂.andE₂.andE₂
  have hRE := weighted_root_lt (pw p (e+e)) p D (pred (pw p (e+e)) * primePowerInverse p (e+e) one)
    qposE hD1
  have incE := quadratic_inclusion (pw p (e+e)) S₀ _ _ s _ δ hqE hJ hrE hαE sqαE
  have eaE := scalar_right_congr (pw p (e+e)) D c
    (MonicCoefficients.unit_basis (pw p (e+e)) D _ S hqE hD1 hRE).eqSymm
  have hparE := (scalar_parameter_image packedEvalBody packedEvalBody (pw p (e+e)) two _ S₀ D _ S
    _ _ s _ _ c qposE incE.andE₁ homE).eqTrans (congrInst2 packedEvalBody eaE.eqSymm (.eqRefl _))
  have symE' := quadratic_action_at p (e+e) S₀ _ _ s e _ _ δ gE _ hqE hJ hrE hαE sqαE symE hparE
  have hee : Γ ⊢[PRAAx] lt e (e+e) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl e) he1)
  have vanE := weighted_reduced_vanish packedEvalBody evenRetraction p (e+e) D S _ _ _ s _ _ e
    (coeffScale (pw p (e+e)) D c (basis (pw p (e+e)) D zero)) δ _ _ hp odd big miss hkE hD2 hJ hrE he hee
    homE retE scalE hαE sqαE symE'
  -- the reduction of the scalar parameter is the same at both precisions
  have hk : Γ ⊢[PRAAx] le one (d+d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have hA : Γ ⊢[PRAAx] inst2 projectBody (coeffScale (pw p (e+e)) D c (basis (pw p (e+e)) D zero))
      (pairT p D) ≐ inst2 projectBody a (pairT p D) :=
    (scalar_reduction p (pw p (e+e)) D c h2 hqE (base_divides_power p (e+e) h2 hkE)).eqTrans
      (scalar_reduction p q D c h2 hq (base_divides_power p (d+d) h2 hk)).eqSymm
  have van : Γ ⊢[PRAAx] jetVanish p D (succ e)
      (scalarAction p D zero zero e (inst2 projectBody a (pairT p D)) p) (p * p) := by
    ipra_rw [hA] at vanE using [subst_jetVanish,subst_scalarAction]
    exact vanE
  -- the inputs of the criterion and the action of the speed at the length `d`
  have inputs := inert_action_inputs p d e S s a δ hp hd odd miss he van
  have seeds := inputs.andE₂.andE₁
  have split := seeds.andE₁
  have hα := seeds.andE₂.andE₂.andE₂.andE₂.andE₁
  have sqα := seeds.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hr := split.andE₂.andE₁
  have hom := split.andE₂.andE₂.andE₁
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q p D u qpos hD1
  have inc := quadratic_inclusion q S₀ J r s α δ hq split.andE₁ hr hα sqα
  have ea : Γ ⊢[PRAAx] a ≐ coeffScalar q D R S c :=
    scalar_right_congr q D c (MonicCoefficients.unit_basis q D R S hq hD1 hR).eqSymm
  have hpar := (scalar_parameter_image packedEvalBody packedEvalBody q two _ S₀ D R S J r s _ x c
    qpos inc.andE₁ hom).eqTrans (congrInst2 packedEvalBody ea.eqSymm (.eqRefl _))
  exact .andI inputs
    (quadratic_action_at p (d+d) S₀ J r s d _ α δ g _ hq split.andE₁ hr hα sqα symD hpar)

#print axioms scalar_reduction
#print axioms inert_scalar_inputs

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
