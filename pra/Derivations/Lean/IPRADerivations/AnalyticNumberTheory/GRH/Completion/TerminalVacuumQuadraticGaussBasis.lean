import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPowers
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! The original quadratic Gauss basis and the cyclotomic generator
are literal observations in one phase list of order P·d. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget rootSample_precision_distance)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open JacobiCharacter (parts_bounded)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaOrdinaryAmplitudes (signed_point_bounded)
open TwistThetaOrdinaryGaussRows (gaussEntry gaussBody gaussSum subst_gaussSum gauss_entry_at)
open TerminalVacuumCyclotomicPowers (generator cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (d P p : PTm n) := pairT d (pairT P p)
def term (d P p i : PTm n) := qmul (primeCharacter d i) (rootSample p (P*d) (P*rem i d))
def body : PTm 2 := term (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def sample (d P p : PTm n) := sum body d (data d P p)
def radius (d : PTm n) := d*cap

ipra_subst data
ipra_subst term [subst_qmul,subst_primeCharacter,subst_rootSample,rem]
ipra_subst sample [subst_data]
ipra_subst radius [cap,pw,subst_ap2]

private theorem term_at (d P p i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data d P p) ≐ term d P p i := by
  simp only [body,inst2,subst_term,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have tail := snd_pair (Γ := Γ) d (pairT P p)
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst tail).eqTrans (fst_pair P p),(congrSnd tail).eqTrans (snd_pair P p),.eqRefl i]
    using [subst_term]

/-- The quadratic Gauss basis is unchanged under literal embedding
into the common larger phase denominator. -/
theorem basis_read (d P p : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] sample d P p ≐ gaussSum d p := by
  unfold sample TwistThetaOrdinaryGaussRows.gaussSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] with [hd,hP] using [subst_data,one]
  ipra_scope i sh Δ
  exact (term_at (sh d) (sh P) (sh p) i).eqTrans
    ((qmul_congr (.eqRefl _) (rootSample_scale_order (sh p) (sh d) (rem i (sh d)) (sh P) hd hP)).eqTrans
      (gauss_entry_at (sh d) (sh p) i).eqSymm)

/-- The primitive cyclotomic phase observes the other power of the
same common generator. -/
theorem generator_read (d P p a : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rootSample p (P*d) (d*rem a P) ≐ generator p P a := by
  have swap : Γ ⊢[PRAAx] rootSample p (P*d) (d*rem a P) ≐ rootSample p (d*P) (d*rem a P) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,mul_comm P d,.eqRefl (d*rem a P)] using [subst_rootSample]
  exact swap.eqTrans (rootSample_scale_order p P (rem a P) d hP hd)

private theorem character_bound (d i : PTm n) :
    Γ ⊢[PRAAx] bounded (primeCharacter d i) one one := by
  have h := parts_bounded (Γ := Γ) d i
  exact signed_point_bounded _ _ one
    (ad_le_of (le_trans h.andE₁ (le_add_left _ _)) (le_trans h.andE₂ (le_add_left _ _)))

/-- A static radius for the original Gauss basis, at every precision. -/
theorem gauss_bound (d p : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (gaussSum d p) (radius d) one := by
  refine uniform_sum_bound gaussBody d (pairT d p) cap one (le_refl _) ?_
  unfold summandsBounded
  ipra_enter [_hi] with [hd] using [cap,pw,subst_ap2,one]
  ipra_scope i sh Δ
  let d' := sh d
  let p' := sh p
  let r := rem i d'
  have hr := le_of_lt (div_mod_at (x := i) (Common.pos_of_one_le hd)).andE₂
  have phase := CharacterRootWrappedProduct.root_sample_bounded p' d' r hd hr
  exact bound_congr (gauss_entry_at d' p' i).eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (character_bound d' i) phase)

private theorem subst_budget {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (productBudget : PTm n) = (productBudget : PTm m) := by
  simp only [productBudget,PTm.subst_add,PTm.subst_mul,pw,subst_ap2,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

/-- Independent finite Machin/Taylor clocks for the same literal
quadratic Gauss basis are controlled by one uniform error. -/
theorem later_distance (d p q t : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (pLate : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (pq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (gaussSum d q) (gaussSum d p) (d*productBudget) (unit t) := by
  ipra_qsum_dist productBudget (unit t) [_hi] with [hd,pLate,pq] using [TwistThetaOrdinaryGaussRows.gaussSum,subst_unit,subst_phasePrecisionFloor,
    subst_budget]
  ipra_scope i sh Δ
  let d' := sh d
  let p' := sh p
  let q' := sh q
  let t' := sh t
  let r := rem i d'
  have hr := le_of_lt (div_mod_at (x := i) (Common.pos_of_one_le hd)).andE₂
  simpa only [subst_budget,d',p',q',t',i,sh,Syn.shift] using
    distance_congr (gauss_entry_at d' q' i).eqSymm (gauss_entry_at d' p' i).eqSymm (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound (primeCharacter d' i) _ _ _ _ (unit_positive t')
      (character_bound d' i) (rootSample_precision_distance p' q' d' r t' hd hr pLate pq))

#print axioms basis_read
#print axioms generator_read
#print axioms gauss_bound
#print axioms later_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussBasis
