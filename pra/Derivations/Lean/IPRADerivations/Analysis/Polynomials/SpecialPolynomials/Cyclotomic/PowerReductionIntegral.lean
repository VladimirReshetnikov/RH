import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReductionInteger
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianIntegralSigns
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Integral coordinates of cyclotomic powers

The companion recurrence preserves integrality for every exponent.
Reading the first period gives the rectangular reduction matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open GaussianMonicCyclicBasis (orbit_zero orbit_succ)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open GaussianTranslatedNonconstant (recode)
open SourceCoefficientReductionSignedScalar (signed)
open SourceCoefficientReductionIntegerReading (integral_zero)
open SourceCoefficientReductionIntegralCoefficients (integral_delta)
open SpreadNeighborIntegral (integer subst_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j : PTm n}

def integral (C m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integer (entry (Syn.shift C) (var 0)))

private def syntaxOf (C m : PTm n) : BFm n :=
  let u := recode (entry (Syn.shift C) (var 0))
  let a := fstT (fstT u)
  .all m (.eq u (signed (fstT a) (sndT a)))

ipra_subst integral [Syn.subst_shift,Syn.shift_subst,subst_integer,subst_entry]

theorem get {C m : PTm n} (h : Γ ⊢[PRAAx] integral C m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integer (entry C i) := by
  ipra_elim h at i with [hi] using [integral,subst_integer,subst_entry]

theorem pad {C m : PTm n} (h : Γ ⊢[PRAAx] integral C m) (i : PTm n) :
    Γ ⊢[PRAAx] integer (padded C m i) := by
  ipra_rcases lt_or_le i m as hi | hi with [h]
  · exact transport (padded_inside _ _ _ hi) (get h hi)
  · exact transport (padded_outside _ _ _ hi) integral_zero

theorem initial (q : PTm n) : Γ ⊢[PRAAx] integral (powers q zero) (phi q) := by
  unfold integral
  ipra_enter [hi] using [subst_powers,subst_integer,subst_entry,phi]
  ipra_scope i sh Δ
  exact transport (orbit_zero _ _ _ _ _ hi) (integral_delta (i+succ zero) (phi (sh q)))

theorem advance (hq : Γ ⊢[PRAAx] le one q)
    (ih : Γ ⊢[PRAAx] integral (powers q j) (phi q)) :
    Γ ⊢[PRAAx] integral (powers q (succ j)) (phi q) := by
  unfold integral
  ipra_enter [hi] with [hq,ih] using [subst_powers,subst_integer,subst_entry,subst_integral,phi]
  ipra_scope i sh Δ
  have hm := AnalyticNumberTheory.Order.phi_positive hq
  exact transport (orbit_succ _ _ _ _ _ _ hm (shape _) hi)
    (difference (pad ih _) (get ih hm) (tail hq hi))

theorem power_integer (j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] integral (powers q j) (phi q) := by
  ipra_binduct j (syntaxOf (powers (Syn.shift q) (var 0)) (phi (Syn.shift q)))
    using [subst_integral,subst_powers,phi]
  · exact initial _
  · ipra_step [ih] with [hq] using [subst_integral,subst_powers,phi]
    exact advance hq ih

theorem matrix_integer (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] integer (cell (reduction q) i j) :=
  transport (at_slot hi hj) (get (power_integer _ hq) (slot_range _ _ hi))

#print axioms power_integer
#print axioms matrix_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
