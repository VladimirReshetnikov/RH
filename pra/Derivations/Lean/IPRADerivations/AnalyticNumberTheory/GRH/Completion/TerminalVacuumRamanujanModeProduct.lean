import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanModeArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPowers
import IPRADerivations.AnalyticNumberTheory.Sieve.QuadraticForms.SievePairSum
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! Pair the two actual root observations in a sampled relative
trace row, retaining the exact unit mask. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open CharacterCyclicRootMultiplication (cyclic_root_product cyclicProductBudget)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (natScale natScale_as_product naturalPoint)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumRamanujanMobius (unitTerm subst_unitTerm)
open TerminalVacuumRamanujanModeArithmetic (offset subst_offset paired_residue)
open TerminalVacuumZetaCoordinate (exponent subst_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mode (p P a i : PTm n) := rootSample p P (rem (a*i) P)

def mask (P j : PTm n) := eqb (gcd (succ j) P) one

def factor (p P i j : PTm n) := natScale (mask P j) (mode p P (succ j) i)

def original (p P A i j k : PTm n) :=
  qmul (unitTerm p P (exponent P k i) j) (mode p P (succ A) k)

def modeled (p P A i j k : PTm n) :=
  qmul (factor p P i j) (mode p P (offset P A j) k)

ipra_subst mode [subst_rootSample,rem]
theorem subst_mask {m : ℕ} (σ : Fin n → PTm m) (P j : PTm n) :
    Syn.subst σ (mask P j) = mask (Syn.subst σ P) (Syn.subst σ j) := by
  simp only [mask,subst_eqb,LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',one,
    PTm.subst_succ,PTm.subst_zero]
ipra_subst factor [GaussianRationalNaturalScale.subst_natScale,subst_mode,subst_mask]
ipra_subst original [subst_qmul,subst_unitTerm,subst_exponent,subst_mode]
ipra_subst modeled [subst_qmul,subst_factor,subst_mode,subst_offset]

theorem mode_bound (p P a i : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (mode p P a i) (TerminalVacuumCyclotomicPowers.cap : PTm n) one :=
  CharacterRootWrappedProduct.root_sample_bounded p P _ hP
    (le_of_lt (div_mod_at (x := a*i) (Common.pos_of_one_le hP)).andE₂)

private theorem paired (p P A i j k t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (hk : Γ ⊢[PRAAx] le k P)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (mode p P (succ j) (exponent P k i)) (mode p P (succ A) k))
      (qmul (mode p P (succ j) i) (mode p P (offset P A j) k))
      (cyclicProductBudget+cyclicProductBudget) (unit t) := by
  let L := succ j*exponent P k i
  let K := succ A*k
  let R := succ j*i
  let S := offset P A j*k
  let x := rem L P
  let w := rem K P
  let y := rem R P
  let z := rem S P
  let pos := Common.pos_of_one_le hP
  have h (a : PTm n) : Γ ⊢[PRAAx] lt (rem a P) P := (div_mod_at (x := a) pos).andE₂
  have reduce (a b : PTm n) : Γ ⊢[PRAAx] rem (rem a P+rem b P) P ≐ rem (a+b) P :=
    rem_add_congr pos (Division.rem_idempotent pos) (Division.rem_idempotent pos)
  have exponents : Γ ⊢[PRAAx] rem (x+w) P ≐ rem (y+z) P :=
    (reduce L K).eqTrans ((paired_residue P A i j k hP hj hk).eqTrans (reduce R S).eqSymm)
  have phase : Γ ⊢[PRAAx] rootSample p P (rem (x+w) P) ≐ rootSample p P (rem (y+z) P) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,exponents] using [subst_rootSample]
  have left := cyclic_root_product p P x w t hP (h L) (h K) late
  have right := cyclic_root_product p P y z t hP (h R) (h S) late
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t)
    (distance_congr (.eqRefl _) phase (.eqRefl _) (.eqRefl _) left)
    (distance_symmetric _ _ _ _ (unit_positive t) right)

private theorem mask_bound (P j : PTm n) :
    Γ ⊢[PRAAx] bounded (naturalPoint (mask P j)) one one :=
  bounded_radius_mono_one (Common.eqb_le_one _ _) (GaussianNamedNaturalScale.natural_point_bound _)

theorem factor_bound (p P i j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (factor p P i j) (TerminalVacuumCyclotomicPowers.cap : PTm n) one := by
  exact GaussianRationalReciprocal.bound_congr (natScale_as_product _ _).eqSymm (one_mul _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_product_one (mask_bound P j) (mode_bound p P (succ j) i hP))

/-- A sampled trace-projector entry is close to the literal
constant input phase times the shifted additive cycle entry. -/
theorem term_distance (p P A i j k t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (hk : Γ ⊢[PRAAx] le k P)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (original p P A i j k) (modeled p P A i j k)
      (cyclicProductBudget+cyclicProductBudget) (unit t) := by
  let b := succ j
  let a := succ A
  let X := mode p P b (exponent P k i)
  let Y := mode p P a k
  let R := mode p P b i
  let S := mode p P (offset P A j) k
  let M := naturalPoint (mask P j)
  let e := exponent P k i
  have root : Γ ⊢[PRAAx] rootSample p P (rem (e*b) P) ≐ X := by
    change Γ ⊢[PRAAx] rootSample p P (rem (e*b) P) ≐ rootSample p P (rem (b*e) P)
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,congrAp2 remF (mul_comm e b) (.eqRefl P)] using [subst_rootSample]
  have e₀ : Γ ⊢[PRAAx] original p P A i j k ≐ qmul M (qmul X Y) := by
    change Γ ⊢[PRAAx] qmul (natScale (mask P j) (rootSample p P (rem (e*b) P))) Y ≐ _
    exact (qmul_congr ((GaussianRationalNaturalScale.natScale_congr (.eqRefl _) root).eqTrans
      (natScale_as_product _ X)) (.eqRefl Y)).eqTrans (GaussianReciprocalHorner.qmul_associative M X Y)
  have e₁ : Γ ⊢[PRAAx] modeled p P A i j k ≐ qmul M (qmul R S) := by
    change Γ ⊢[PRAAx] qmul (natScale (mask P j) R) S ≐ _
    exact (qmul_congr (natScale_as_product _ R) (.eqRefl S)).eqTrans (GaussianReciprocalHorner.qmul_associative M R S)
  exact distance_congr e₀.eqSymm e₁.eqSymm (one_mul _) (.eqRefl _)
    (distance_mul_left_one (unit_positive t) (mask_bound P j) (paired p P A i j k t hP hj hk late))

#print axioms term_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanModeProduct
