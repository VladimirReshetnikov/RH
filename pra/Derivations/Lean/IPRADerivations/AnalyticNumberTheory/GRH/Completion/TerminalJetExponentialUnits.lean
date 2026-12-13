import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialDirections

/-! The rational unit in the directional identity can be an arbitrary
finite product of powers of direction determinants. Invertibility over
the p-integral rationals suffices for the unit part of each matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (value nonzero subst_value subst_nonzero value_multiply value_power)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integralMatrix inverseAgreement determinant_unit_of_integral_inverse)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalScalarDeterminantGaussianEmbedding (product product_zero product_succ subst_product
  determinant subst_determinant)
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isUnit (p x : PTm n) := nonzero x ⋏ ZT.eq (value p x) (ZT.ofNat zero)
ipra_subst isUnit

theorem unit_mul (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] isUnit p x)
    (b : Γ ⊢[PRAAx] isUnit p y) : Γ ⊢[PRAAx] isUnit p (multiply x y) := by
  have v := value_multiply p x y hp a.andE₁ b.andE₁
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_add,ZT.toZ_eq a.andE₂,ZT.toZ_eq b.andE₂]
  ipra_close

theorem unit_power (p x k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] isUnit p x) :
    Γ ⊢[PRAAx] isUnit p (power x k) := by
  have v := value_power p x k hp a.andE₁
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_mul,ZT.toZ_eq a.andE₂]
  ipra_close

theorem unit_product (b : PTm 2) (p m y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      isUnit (Syn.shift p) (inst2 b (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] isUnit p (product b m y) := by
  ipra_induct_upto m (⟨le_QF _ _,trivial⟩) using [subst_isUnit,subst_product]
  · ipra_rw [product_zero b y] using [subst_isUnit]
    exact one_value _ hp
  · ipra_step [ih,hi] with [hp] using [Fermat.subst_prime,subst_isUnit,subst_product]
    ipra_rw [product_succ b _ _] using [subst_isUnit]
    exact unit_mul _ _ _ hp ih (h.allOpen.wk.wk.impE hi)

variable (A E H K : PTm 2)

def units (p m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let a := inst2 A (var 0) (Syn.shift y)
    let e := inst2 E (var 0) (Syn.shift y)
    let h := inst2 H (var 0) (Syn.shift y)
    integralMatrix (Syn.shift p) a h ⋏ integralMatrix (Syn.shift p) e h ⋏ inverseAgreement a e h)

def determinantProduct (m y : PTm n) := product (power (determinant A H) K) m y

theorem determinant_unit (p m y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (data : Γ ⊢[PRAAx] units A E H p m y) :
    Γ ⊢[PRAAx] isUnit p (determinantProduct A H K m y) := by
  unfold determinantProduct
  refine unit_product _ _ _ _ hp ?_
  ipra_enter [hi] with [hp] using [Fermat.subst_prime]
  have t := data.allOpen.wk.impE hi
  simp only [inst2,subst_power,subst_determinant]
  exact unit_power _ _ _ hp (determinant_unit_of_integral_inverse _ _ _ _ hp
    t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂)

#print axioms unit_mul
#print axioms unit_power
#print axioms unit_product
#print axioms determinant_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
