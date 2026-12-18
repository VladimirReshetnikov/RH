import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCompactCharges
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarChainSections

/-! # A pair of level models from a single scalar list

In positive dimension a nonzero coefficient z and a regular list tᵢ
suffice. The first model realizes the tᵢ on one coordinate. The second
has unit determinant on every step, so the scalar ratio is z and the
volume ratio is z^d ∏ tᵢ. Division by one normalizes rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalCommutingDeterminants
open RationalDividedPowers (scalar_one_power one_squared)
open RationalDivision (divide divide_rationalEq_congr rationalEq_of_eq rationalEq_trans rationalEq_refl)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (ratProd ratProd_ones)
open RationalLiftChainExchange renaming inst1 → readAt
open RationalMatrixAlgebra (identityMat)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_one)
open RationalProductValues (regular)
open RationalPulledMetric (common levelAmount)
open RationalScalarPowerGaussianEmbedding (power subst_power)

structure ScalarLevel where
  d : PTm 1
  Z : PTm 1
  T : PTm 2
  key : PTm 2

namespace ScalarLevel

variable {Δ : List (Fm PTm 2)} {v m : PTm 1} (X : ScalarLevel)

def unit : ScalarLevel := { X with Z := scalarOne, T := scalarOne }

def model : LevelModel :=
  ⟨sections X.T X.d,scalarOne,X.d,identityMat X.d,scalarOne,common (identityMat X.d),
    scalarOne,X.Z,X.key⟩

def scalar := readAt X.Z X.key

def volume (m : PTm 1) :=
  multiply (power X.scalar (readAt X.d X.key)) (ratProd X.T (Syn.shift m) X.key)

def required (v m : PTm 1) :=
  readAt X.d X.key ≐ Syn.shift v ⋏ nonzero X.scalar ⋏ regular X.T (Syn.shift m) X.key

theorem unit_required (e : Δ ⊢[PRAAx] readAt X.d X.key ≐ Syn.shift v) :
    Δ ⊢[PRAAx] X.unit.required v m := by
  refine .andI e (.andI ?_ (regular_ones _ _))
  simp only [unit,scalar,readAt,subst_scalarOne]
  exact (value_one two prime_two).andE₁

theorem model_required (hv : Δ ⊢[PRAAx] le one (Syn.shift v)) (h : Δ ⊢[PRAAx] X.required v m) :
    Δ ⊢[PRAAx] X.model.required v m := by
  have hd := le_congr (.eqRefl _) h.andE₁.eqSymm hv
  exact .andI h.andE₁ (.andI (commuting_sections X.T _ hd) (.andI (regular_ones _ _)
    (.andI h.andE₂.andE₁ (.andI (triangle_ones _ _) (regular_sections hd h.andE₂.andE₂)))))

theorem scalar_ratio (m : PTm 1) :
    Δ ⊢[PRAAx] divide (X.model.scalar m) (X.unit.model.scalar m) ≐ divide X.scalar scalarOne := by
  have e : Δ ⊢[PRAAx] rationalEq (X.unit.model.scalar m) scalarOne := by
    have base := scalar_sections (Γ := Δ) X.unit.scalar (Syn.shift m) X.key
    simp only [unit,scalar,readAt,subst_scalarOne] at base
    simpa only [unit,model,LevelModel.scalar,readAt,subst_scalarOne] using base
  exact divide_rationalEq_congr (nonzero_of_rationalEq (value_one two prime_two).andE₁ e)
    (scalar_sections _ _ _) e

theorem volume_ratio (m : PTm 1) (hd : Δ ⊢[PRAAx] le one (readAt X.d X.key)) :
    Δ ⊢[PRAAx] divide (X.model.amount m) (X.unit.model.amount m) ≐ divide (X.volume m) scalarOne := by
  have e : Δ ⊢[PRAAx] X.unit.model.amount m ≐ scalarOne := by
    refine (amount_sections scalarOne scalarOne (Syn.shift m) hd).eqTrans ?_
    rw [show readAt scalarOne X.key = scalarOne from subst_scalarOne _]
    ipra_rw [ratProd_ones,scalar_one_power] using [subst_multiply]
    exact one_squared
  exact divide_rationalEq_congr
    (nonzero_of_rationalEq (value_one two prime_two).andE₁ (rationalEq_of_eq e))
    (rationalEq_of_eq (amount_sections X.T X.Z _ hd)) (rationalEq_of_eq e)

theorem step_ratio {n : ℕ} {Γ : List (Fm PTm n)} {x : PTm n} (i : PTm n)
    (hd : Γ ⊢[PRAAx] le one (readAt X.d x)) :
    Γ ⊢[PRAAx] divide (inst2 X.model.step i x) (inst2 X.unit.model.step i x) ≐
      divide (inst2 X.T i x) scalarOne := by
  have e := step_section scalarOne i hd
  rw [show inst2 scalarOne i x = scalarOne from subst_scalarOne _] at e
  exact divide_rationalEq_congr (nonzero_of_rationalEq (value_one two prime_two).andE₁ e)
    (step_section _ _ hd) e

#print axioms unit_required
#print axioms model_required
#print axioms scalar_ratio
#print axioms volume_ratio
#print axioms step_ratio

end ScalarLevel
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
