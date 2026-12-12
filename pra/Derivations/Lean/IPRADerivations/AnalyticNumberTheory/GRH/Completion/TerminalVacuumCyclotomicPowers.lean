import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Core.InductTactics
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! Actual powers of a sampled cyclotomic generator read the same
phases used in the unit-labelled trace. A shared observation clock
pays this comparison uniformly over a bounded power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPowers

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open ChangedLevelPrimeIdentity (root_at_zero)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone power power_zero power_succ subst_power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generator (p P a : PTm n) := rootSample p P (rem a P)

def observed (p P a i : PTm n) := rootSample p P (rem (a*i) P)

def cap : PTm n := pw (num 3) (num 8)
def growth : PTm n := cap+cyclicProductBudget
def allowance (i : PTm n) := pw growth i
def accuracy (N t : PTm n) := t+binaryLength (allowance N)
def clock (N t : PTm n) := phasePrecisionFloor (accuracy N t)

ipra_subst generator [subst_rootSample,rem]
ipra_subst observed [subst_rootSample,rem]
ipra_subst allowance [growth,cap,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget,pw,PTm.subst_num,two]
ipra_subst accuracy [subst_allowance,GaussianRootSchedule.subst_binaryLength]
ipra_subst clock [subst_accuracy,subst_phasePrecisionFloor]

private def comparison (p P a i s : PTm n) : Fm PTm n :=
  distanceBounded (power (generator p P a) i) (observed p P a i) (allowance i) (unit s)

ipra_subst comparison [subst_generator,subst_observed,subst_allowance,subst_power,subst_distanceBounded,
  GaussianCoefficientNameBounds.subst_unit]

private theorem root_congr (p P : PTm n) {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rootSample p P a ≐ rootSample p P b := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,eq] using [subst_rootSample]

private theorem growth_positive : Γ ⊢[PRAAx] le one (growth : PTm n) := by
  have positive : Γ ⊢[PRAAx] le one (num 3) := Common.one_le_succ two
  exact le_trans (pw_one_le positive (num 8)) (le_add_right _ _)

private theorem successor_allowance (i : PTm n) :
    Γ ⊢[PRAAx] le (cap*allowance i+cyclicProductBudget) (allowance (succ i)) := by
  let E := allowance i
  let B : PTm n := cyclicProductBudget
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le growth_positive i
  have expand : Γ ⊢[PRAAx] cap*E+B*E ≐ allowance (succ i) :=
    (add_mul cap B E).eqSymm.eqTrans ((mul_comm _ _).eqTrans (pw_succ growth i).eqSymm)
  exact le_congr (.eqRefl _) expand
    (add_le_add_left (cap*E) (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hE)))

private theorem successor (p P a i s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (prior : Γ ⊢[PRAAx] distanceBounded (power (generator p P a) i) (observed p P a i) (allowance i) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (power (generator p P a) (succ i)) (observed p P a (succ i))
      (allowance (succ i)) (unit s) := by
  let r := rem a P
  let v := rem (a*i) P
  let g := generator p P a
  let u := power g i
  let y := observed p P a i
  have pos := Common.pos_of_one_le hP
  have hr := (div_mod_at (x := a) pos).andE₂
  have hv := (div_mod_at (x := a*i) pos).andE₂
  have read : Γ ⊢[PRAAx] rem (r+v) P ≐ rem (a*succ i) P :=
    (rem_add_congr pos (Division.rem_idempotent pos) (Division.rem_idempotent pos)).eqTrans
      (congrAp2 remF (by ipra_ring) (.eqRefl P))
  have bound := unit_positive (Γ := Γ) s
  have first := distance_mul_left_one bound (root_sample_bounded p P r hP (le_of_lt hr)) prior
  have ordered := (qmul_commutative (Γ := Γ) g u).eqTrans (power_succ g i).eqSymm
  have trans := distance_congr ordered (.eqRefl (qmul g y)) (.eqRefl _) (.eqRefl _) first
  have phase := distance_congr (.eqRefl (qmul g y)) (root_congr p P read) (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p P r v s hP hr hv hp)
  exact distance_radius_mono_same bound (successor_allowance i)
    (distance_triangle_same _ _ _ _ _ _ bound trans phase)

/-- Reading a monomial by Gaussian-rational powering or by the
single sampled additive phase gives cofinally the same value. -/
theorem compare (p P a i s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] comparison p P a i s := by
  ipra_induct_upto i (by simp [comparison, distanceBounded, bounded, RationalArgmin.rationalLE, le_QF]) using [subst_comparison]
  · have read : Γ ⊢[PRAAx] observed p P a zero ≐ qone :=
      (root_congr p P ((congrAp2 remF (mul_zero a) (.eqRefl P)).eqTrans (rem_zero P))).eqTrans
        (root_at_zero p P hP)
    have base := distance_radius_mono_same (unit_positive (Γ := Γ) s) (zero_le (allowance (zero : PTm n)))
      (distance_refl_zero (qone : PTm n) (unit s) (unit_positive s))
    exact distance_congr (power_zero _).eqSymm read.eqSymm (.eqRefl _) (.eqRefl _) base
  · let S (v : PTm n) := Syn.shift v
    let j : PTm (n+1) := var 0
    let previous := comparison (S p) (S P) (S a) j (S s)
    let Δ := lt j (S i) :: previous :: Γ.map Fm.shift
    have positive : Δ ⊢[PRAAx] le one (S P) := (Order.shift_one_le hP).wk.wk
    have paid : Δ ⊢[PRAAx] le (phasePrecisionFloor (S s)) (S p) := by
      simpa only [Δ,S,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor] using hp.shift.wk.wk
        (ψ := lt j (S i))
    exact (successor (S p) (S P) (S a) j (S s) positive paid (Prf.hyp1 : Δ ⊢[PRAAx] previous) :
      Δ ⊢[PRAAx] comparison (S p) (S P) (S a) (succ j) (S s))

/-- One clock works for each monomial in the finite basis and for
each unit-labelled generator at the same conductor. -/
theorem uniform_at (p P a i N t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] le i N) (hp : Γ ⊢[PRAAx] le (clock N t) p) :
    Γ ⊢[PRAAx] distanceBounded (power (generator p P a) i) (observed p P a i) one (unit t) := by
  let s := accuracy N t
  let b := binaryLength (allowance N)
  have bound := le_trans (pw_le_pw_exp growth_positive hi) (binary_length_correct (Γ := Γ) (allowance N)).andE₁
  have paid := mul_le_mul_right (unit t) bound
  have round : Γ ⊢[PRAAx] unit b*unit t ≐ one*unit s :=
    (mul_comm _ _).eqTrans ((pw_add two t b).eqSymm.eqTrans (one_mul _).eqSymm)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t)
    (le_congr (.eqRefl _) round paid) (compare p P a i s hP hp)

/-- Every multiple of the conductor has near-unit value at the same
phase clock that pays the original powers up to the given cutoff. -/
theorem period_multiple (p P a i N t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] le i N) (divides : Γ ⊢[PRAAx] dvd P i) (hp : Γ ⊢[PRAAx] le (clock N t) p) :
    Γ ⊢[PRAAx] distanceBounded (power (generator p P a) i) qone one (unit t) := by
  have eq : Γ ⊢[PRAAx] rem (a*i) P ≐ zero := dvd_congr (mul_comm i a)
    (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul' (Common.pos_of_one_le hP) a divides)
  have read := (root_congr p P eq).eqTrans (root_at_zero p P hP)
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
    (uniform_at p P a i N t hP hi hp)

/-- At the period, the actual powers approach one in the original
observation chart. -/
theorem period (p P a t : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (clock P t) p) :
    Γ ⊢[PRAAx] distanceBounded (power (generator p P a) P) qone one (unit t) :=
  period_multiple p P a P P t hP (le_refl P)
    (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' (Common.pos_of_one_le hP)) hp

#print axioms uniform_at
#print axioms period_multiple
#print axioms period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPowers
