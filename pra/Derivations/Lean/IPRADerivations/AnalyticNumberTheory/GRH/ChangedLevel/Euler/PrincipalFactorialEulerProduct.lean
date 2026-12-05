import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.FactorialLevelEulerProduct
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness

/-! A factorial target makes the finite principal correction invert the
original raw head within one half. The short cutoff M certifying the
factorial target is chosen before the finer comparison cutoff L. Thus the
length needed by the prime chain never constrains the choice of M. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFactorialEulerProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_singleton)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianEulerCorrection (correction)
open GaussianDyadicRowTail (cutoff)
open GaussianBoundedInverseApartness (factor_lower lower_near_one)
open ChangedLevelPrimeProduct (chain_product_eq_correction chain_product_reindex maskProduct)
open ChangedLevelPrimeMask (mask)
open PrincipalPrimeFactorTable (table subst_table at_prime row_zero clocks)
open PrincipalPrimePrefix (data subst_data row_at)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open CorrectedCharacterWeightedTail (body)
open FactorialLevelEulerProduct (modulus subst_modulus modulus_positive nonunit)
open PrincipalPrimeProduct (cost mask_product)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem correction_eq (q m K p a b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    let Z := table q m K p a b tp tn den
    Γ ⊢[PRAAx] maskProduct q m Z ≐ correction (q*m) Z := by
  intro Z
  refine (chain_product_reindex q m Z hq hm).eqSymm.eqTrans (chain_product_eq_correction q m Z hq hm ?_)
  refine .allI (.impI (.impI ?_))
  let sh (z : PTm n) := Syn.shift z
  let d : PTm (n+1) := var 0
  let Δ := (mask d (sh q) ≐ one) :: lt d (succ (sh q*sh m)) :: Γ.map Fm.shift
  have eq : Δ ⊢[PRAAx] isP d*eqb (rem (sh q) d) zero ≐ one := by
    have h : Δ ⊢[PRAAx] mask d (sh q) ≐ one := Prf.hyp0
    unfold mask at h
    rw [inst2_e] at h
    exact h
  have hi : Δ ⊢[PRAAx] isP d ≐ one := (isP_01 d).orE
    (succ_ne_zero' _ (eq.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))) Prf.hyp0
  have bit := (((congrMul hi (.eqRefl _)).eqTrans (one_mul _)).eqSymm.eqTrans eq)
  have hd := Order.le_of_lt_succ (Prf.hyp1 : Δ ⊢[PRAAx] lt d (succ (sh q*sh m)))
  simpa only [Δ,d,sh,Z,Syn.shift,subst_table,PTm.subst_succ,PTm.subst_mul] using
    (at_prime (sh q) (sh m) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) d hd).eqTrans
      (row_zero (sh q) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) d (prime_of_isP hi) (Common.eq_of_eqb bit))

theorem unit_prefix (q M K p a b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rawHead M (modulus q M) K p a b tp tn den ≐ qone := by
  let Q := modulus q M
  let x := data Q K p a b tp tn den
  have hQ := modulus_positive q M hq
  have first := (row_at Q K p a b tp tn den zero hQ).eqTrans ((qmul_congr
    (radius_congr (eqb_of_eq (AnalyticNumberTheory.PowerResidue.gcd_one_left Q)) (.eqRefl one))
    (ChangedLevelPrimeIdentity.weighted_phase_one K p a b tp tn den)).eqTrans (qmul_one_right _ qone_canonical))
  refine (RetainedGaussianZeroTail.sum_without_zero_tail body one M x hM ?_).eqTrans
    (GaussianRationalFiniteSum.sum_singleton body x first qone_canonical)
  refine .allI (.impI (.impI ?_))
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := le one i :: lt i (sh M) :: Γ.map Fm.shift
  let Q' := modulus (sh q) (sh M)
  have mask0 : Δ ⊢[PRAAx] PrincipalTaylorCommonHead.unitSample Q' (succ i) ≐ qzero :=
    radius_congr (eqb_of_ne (nonunit (sh q) (sh M) i Prf.hyp1 Prf.hyp0)) (.eqRefl one)
  have row := row_at (Γ := Δ) Q' (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i
    (modulus_positive (sh q) (sh M) (Order.shift_one_le hq).wk.wk)
  simpa only [Δ,sh,i,Q',Q,x,Syn.shift,subst_data,subst_modulus,PTm.subst_succ,PTm.subst_zero,one] using
    row.eqTrans ((qmul_congr mask0 (.eqRefl _)).eqTrans (qmul_zero_left _))

def shortStage (R : PTm n) : PTm n := binaryLength (num 32*R)
def chainStage (M R : PTm n) : PTm n := binaryLength (num 4*cost (fact M) R)
def target (q M K p a b tp tn den : PTm n) : PTm n :=
  correction (modulus q M) (table q (fact M) K p a b tp tn den)

/-- The Euler correction times the source raw head is within 1/2 of
one at arbitrary refinements of the given sampler and row clocks. -/
theorem near_unit (q M L K p a b tp tn den R t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hM : Γ ⊢[PRAAx] le (cutoff R (shortStage R)) M)
    (hu : Γ ⊢[PRAAx] le (shortStage R) t) (ht : Γ ⊢[PRAAx] le (chainStage M R) t)
    (hl : Γ ⊢[PRAAx] le (cutoff R t) L) (hP : Γ ⊢[PRAAx] le (t+binaryLength (L*num 316)) p)
    (hK : Γ ⊢[PRAAx] le (clocks (modulus q M) L p a b tp tn den) K) :
    Γ ⊢[PRAAx] distanceBounded (qmul (target q M K p a b tp tn den) (rawHead L q K p a b tp tn den)) qone one two := by
  let Q := modulus q M
  let v := rawHead L q K p a b tp tn den
  let y := rawHead L Q K p a b tp tn den
  let z := target q M K p a b tp tn den
  let u := shortStage R
  let c := cost (fact M) R
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ _
  have hQ := modulus_positive q M hq
  have hpos := le_trans (unit_positive _) hM
  have lm := le_trans (unit_monotone (mul_le_mul_right R hu)) hl
  have raw := PrincipalPrimeFactor.head_tail Q L M K p a b tp tn den R u hQ hp hb hn hr hg lm hM
  have tail := distance_congr (.eqRefl _) (unit_prefix q M K p a b tp tn den hq hpos) (.eqRefl _) (.eqRefl _) raw
  have e₀ : Γ ⊢[PRAAx] distanceBounded y qone one (num 4) := distance_radius_mono _ _ _ _ _ _ (unit_positive u) h4
    (le_congr (by ipra_ring) (one_mul _).eqSymm (binary_length_correct (num 32*R)).andE₁) tail
  have hm := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) M)
  have fold := mask_product q (fact M) L K p a b tp tn den R t hq hm hp hb hn hr hg hl hK hP
  have prodEq := (qmul_congr (.eqRefl v) (correction_eq q (fact M) K p a b tp tn den hq hm)).eqTrans (qmul_commutative v z)
  have fold' := distance_congr (.eqRefl _) prodEq (.eqRefl _) (.eqRefl _) fold
  have e₁ : Γ ⊢[PRAAx] distanceBounded y (qmul z v) one (num 4) := distance_radius_mono _ _ _ _ _ _ (unit_positive t) h4
    (le_congr (mul_comm _ _) (one_mul _).eqSymm (le_trans (binary_length_correct (num 4*c)).andE₁ (unit_monotone ht))) fold'
  have both := distance_triangle_same _ y _ _ _ _ h4 (distance_symmetric _ _ _ _ h4 e₁) e₀
  exact distance_radius_mono _ _ _ _ _ _ h4 Common.one_le_two (le_of_eq_add (d := zero) (by ipra_ring)) both

theorem varying_lower (q M L K p b tp tn den t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hM : Γ ⊢[PRAAx] le (cutoff b (shortStage b)) M)
    (hu : Γ ⊢[PRAAx] le (shortStage b) t) (ht : Γ ⊢[PRAAx] le (chainStage M b) t)
    (hl : Γ ⊢[PRAAx] le (cutoff b t) L) (hP : Γ ⊢[PRAAx] le (t+binaryLength (L*num 316)) p)
    (hK : Γ ⊢[PRAAx] le (clocks (modulus q M) L p (b+one) b tp tn den) K) :
    Γ ⊢[PRAAx] lower (target q M K p (b+one) b tp tn den) one (num 24*b) := by
  have gap' : Γ ⊢[PRAAx] gap b (b+one) b := .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by ipra_ring))
  have near := near_unit q M L K p (b+one) b tp tn den b t hq hb hn hp hb gap' hM hu ht hl hP hK
  have upper := PrincipalRawPrefixUpper.varying q L K p b tp tn den hq hp hb hn
  have B := positive_product _ _ (Common.one_le_succ (num 11)) hb
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (factor_lower _ _ one two _ Common.one_le_two B (lower_near_one _ near) upper)

def minimum (b : PTm n) : PTm n := cutoff b (shortStage b)
def stage (M b : PTm n) : PTm n := shortStage b + chainStage M b
def length (M b : PTm n) : PTm n := cutoff b (stage M b)
def phaseFloor (M b : PTm n) : PTm n := stage M b + binaryLength (length M b*num 316) + num 7

/-- A literal PR schedule in which M is chosen before the longer
comparison cutoff. Both sample clocks can then be freely refined. -/
theorem scheduled_lower (q M K p b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den) (hM : Γ ⊢[PRAAx] le (minimum b) M)
    (hp : Γ ⊢[PRAAx] le (phaseFloor M b) p)
    (hK : Γ ⊢[PRAAx] le (clocks (modulus q M) (length M b) p (b+one) b tp tn den) K) :
    Γ ⊢[PRAAx] lower (target q M K p (b+one) b tp tn den) one (num 24*b) :=
  varying_lower q M (length M b) K p b tp tn den (stage M b) hq hb hn
    (le_trans (le_add_left _ _) hp) hM (le_add_right _ _) (le_add_left _ _) (le_refl _)
    (le_trans (le_add_right _ _) hp) hK

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFactorialEulerProduct
