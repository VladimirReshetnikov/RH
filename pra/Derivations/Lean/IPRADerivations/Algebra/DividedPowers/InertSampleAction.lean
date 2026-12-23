import IPRADerivations.Algebra.DividedPowers.InertWeightedAction
import IPRADerivations.Algebra.DividedPowers.MonicRoot
import IPRADerivations.Algebra.FiniteSeries.TranslatedEmbedding
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # An inert action at the sample length

When the p² row is present, the symmetry gives vanishing below p².
Only the multiplication series over the residue ring needs to be
extended to the length used by the leading coefficient calculation.
The symmetry and original packet stay at the requested precision.

Choose the scalar from the reduction of the parameter before forming
the weighted relation. A zero residue is replaced by one. This gives
a unit even when the leading row is outside the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd weightedRoot weighted_root_lt
  weighted_root_low)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open ModularArithmetic (base_divides_power not_dvd_of_lt par_of_rem_two primePowerInverse)
open ExponentialScales (inertDegree inert_square inert_degree)
open Primes (prime)
open Coefficients MonicCoefficients CoordinateCoefficients PackedMonicCoefficients
open TableRing OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
ipra_subst inertLeadingScalar [subst_entry,subst_scalarAction,subst_inst2]

def inertSampleScalar (p D a : PTm n) :=
  let b := inertLeadingScalar p D a
  select (eqb (rem b p) zero) b one

omit [Coefficients] in
ipra_subst inertSampleScalar [subst_select,subst_eqb,subst_inertLeadingScalar,rem]

theorem inert_sample_scalar_unit (p D a : PTm n) (h2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (dvd p (inertSampleScalar p D a)) := by
  let b := inertLeadingScalar p D a
  change Γ ⊢[PRAAx] neg (rem (select (eqb (rem b p) zero) b one) p ≐ zero)
  ipra_cases (eq_or_ne (rem b p) zero) as [z,nz] with [h2]
  · ipra_rw [select_one _ b one (eqb_of_eq z)]
    exact not_dvd_of_lt (le_refl one) h2
  · ipra_rw [select_zero _ b one (eqb_of_ne nz)]
    exact nz

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- Read the actual leading scalar as soon as degree p² is present.
The weight u and the split extension are arbitrary. -/
theorem weighted_action_at_square (f g : PTm 2) (p k D S u J r s x y d a δ α G : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p δ) (hD : Γ ⊢[PRAAx] le two D)
    (live : Γ ⊢[PRAAx] le (p*p) d) (hdk : Γ ⊢[PRAAx] lt d k)
    (split : let q := pw p k
      Γ ⊢[PRAAx] splitCoeffMap f g q D (weightedRoot q p u) S J r s x y)
    (fix : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sq : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (sym : let q := pw p k
      let Y := translatedCoordinate p k J r s d (inst2 f a x)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y G) :
    let q := pw p k
    let R := weightedRoot q p u
    let b := inertLeadingScalar p D a
    Γ ⊢[PRAAx] neg (dvd p b) ⋏
      projectedCurveAction p k D (inertDegree p) D R S zero zero d a (coeffScalar q D R S p) b
        (scalarAction q D R S d a p) := by
  intro q R b
  let e := p*p+p*p+p+p
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hd := le_trans (Common.one_le_mul _ _ pos pos) live
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le d) hdk
  have hq := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have dv := base_divides_power p k h2 hk
  have hD1 := le_trans Common.one_le_two hD
  have hR := weighted_root_lt q p D u qpos hD1
  have hU : Γ ⊢[PRAAx] lt zero (pw p D) := pw_one_le pos D
  have hJ := split.andE₁
  have hr := split.andE₂.andE₁
  have maps := split.andE₂.andE₂
  have hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p D zero zero (pairT p D) :=
    projection_hom p q D D R S zero h2 hq dv hD1 (le_refl D) hR (weighted_root_low q p D u pos qpos dv)
  have ext := projected_prime_square_of_speed p k J r s d (inst2 f a x) δ α G hp (par_of_rem_two p odd)
    (PhiLower.three_le_of_odd_prime hp odd) miss hk hd hdk hJ hr fix sq sym (le_trans live (le_succ_self d))
  have low := reduced_vanish_descent_hom f g p q D R S J r s zero zero _ zero x y d a (p*p)
    h2 hq dv hD1 hR hU hJ hr (residue_relation_lt q p J r pos) hom (full_hom q p J r s zero hq h2 dv hJ hr)
    maps.andE₁ maps.andE₂.andE₁ maps.andE₂.andE₂ ext
  have room : Γ ⊢[PRAAx] le (p*p) e :=
    le_trans (le_trans (le_add_right (p*p) (p*p)) (le_add_right _ p)) (le_add_right _ p)
  have van := scalar_vanish_length p D zero zero d e _ p (p*p) h2 hD1 hU live room low
  exact weighted_action_of_vanish p k D S u d e a hp odd hk hD hd (le_refl e) van

/-- The single symmetry at the requested length supplies the p-action,
including its guarded leading row, for every positive sample length. -/
theorem inert_sample_action (p d S a δ t g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let b := inertSampleScalar p D a
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D t u δ
    let α := monicRoot p k D t u δ
    let Y := translatedCoordinate p k J r t d (inst2 packedEvalBody a x)
    (Γ ⊢[PRAAx] jetRescale q J r t (succ d) α Y ≐ evalJet q J r t d (succ d) Y g) →
    (Γ ⊢[PRAAx] scalarCurveAction p k D D R S d a (coeffScalar q D R S p) b
      (scalarAction q D R S d a p)) := by
  intro k q D b u R J r x α Y sym
  have pos := le_trans Common.one_le_two hp.andE₁
  have hk := le_trans hd (le_add_right d d)
  have hdk : Γ ⊢[PRAAx] lt d k := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := inert_degree p hp.andE₁
  have hD1 := le_trans Common.one_le_two hD
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD1
  have split := (translation_split_linear q p D S u δ t hq hD).andE₁
  have root := monic_root p k D t u δ hp hk hD1 odd (noRoot_not_dvd pos miss)
  refine .andI (translated_scalar_action p k D R S d a p hp hq hD1 hR hd pos) (.impI ?_)
  have live : lt (succ D) (succ d) :: Γ ⊢[PRAAx] lt (succ D) (succ d) := .hyp0
  have hpd := le_congr (inert_square p hp.wk) (.eqRefl d) (Common.le_of_lt_succ live)
  have act := weighted_action_at_square packedEvalBody evenRetraction p k D S u J r t x
    (translatedData q D R S δ) d a δ α g hp.wk odd.wk miss.wk hD.wk hpd hdk.wk split.wk
    root.andE₁.wk root.andE₂.wk sym.wk
  have eq : lt (succ D) (succ d) :: Γ ⊢[PRAAx] b ≐ inertLeadingScalar p D a :=
    select_zero _ _ _ (eqb_of_ne act.andE₁)
  have row := act.andE₂.andE₂.impE live
  exact .andI row.andE₁ (row.andE₂.eqTrans (coeff_scale_congr_scalar p D _ eq.eqSymm))

#print axioms inert_sample_scalar_unit
#print axioms weighted_action_at_square
#print axioms inert_sample_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
