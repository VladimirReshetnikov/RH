import IPRADerivations.Algebra.FiniteSeries.TraceDescent
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledNaturalSums
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NegativeAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.UnitDivisionAgreement

/-! # Recover a rational scalar from a cyclic coefficient table

A single natural multiplier c clears the coefficients of a rational
polynomial Y of length t+1. The same multiplier suffices for the
rational trace ((t+1)Y₀ − Y(1))/t whenever p does not divide t. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis
open RationalPrimeDivisibility
open RationalArithmetic (multiply negative add subst_multiply subst_negative subst_add multiply_guard)
open RationalAlgebra (multiply_add multiply_negative multiply_associative add_congr)
open RationalNaturalFractions (unitWeight subst_unitWeight)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode natCode_add subst_natCode)
open RationalFiniteSum (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalAtOne (Y m : PTm n) :=
  RationalFiniteSum.sum (entry (var 1) (var 0)) m Y
ipra_subst rationalAtOne [subst_sum]

def rationalTrace (Y t : PTm n) :=
  unitWeight (add (multiply (entry Y zero) (natCode (succ t))) (negative (rationalAtOne Y (succ t)))) t
ipra_subst rationalTrace [subst_unitWeight,subst_add,subst_multiply,subst_entry,subst_natCode,
  subst_negative,subst_rationalAtOne]

def clearedTable (p k c m Y A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    agreesAt (Syn.shift p) (Syn.shift k)
      (multiply (natCode (Syn.shift c)) (entry (Syn.shift Y) (var 0)))
      (natCode (entry (Syn.shift A) (var 0))))
ipra_subst clearedTable [subst_agreesAt,subst_multiply,subst_natCode,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem cleared_table_at (p k c m Y A j : PTm n)
    (h : Γ ⊢[PRAAx] clearedTable p k c m Y A) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (entry Y j)) (natCode (entry A j)) := by
  ipra_elim h at j with [hj] using [clearedTable,subst_agreesAt,subst_multiply,subst_natCode,subst_entry]

theorem cleared_at_one (p k c m Y A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] clearedTable p k c m Y A) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) (rationalAtOne Y m)) (natCode (traceAtOne A m)) := by
  refine scaled_natural_sum (entry (var 1) (var 0)) (entry (var 1) (var 0)) _ _ _ _ _ _ hp ?_
  ipra_enter [hi]
  simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact h.allOpen.wk.impE hi

theorem rational_trace_agreement (p k c t u Y A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one t) (unit : Γ ⊢[PRAAx] neg (dvd p t))
    (inv : Γ ⊢[PRAAx] rem (t*u) (pw p k) ≐ rem one (pw p k))
    (h : Γ ⊢[PRAAx] clearedTable p k c (succ t) Y A) :
    let X := multiply (natCode c) (rationalTrace Y t)
    Γ ⊢[PRAAx] integral p X ⋏ agreesAt p k X (natCode (traceScalar (pw p k) t u A)) := by
  intro X
  have head := cleared_table_at _ _ _ _ _ _ _ h (Common.one_le_succ t)
  have left := multiply_natural (succ t) hp head
  have right := agree_negative_natural hp (cleared_at_one _ _ _ _ _ _ hp h)
  have num := agree_congr
    ((add_congr (multiply_associative _ _ _) (multiply_negative _ _).eqSymm).eqTrans
      (multiply_add _ _ _).eqSymm)
    (natCode_add _ _) (agree_add hp left right)
  have div := agree_unit_division p k _ _ t u hp ht unit inv (multiply_guard _ _) num
  unfold X rationalTrace unitWeight
  ipra_rw [← multiply_associative] using [RationalDeterminantPrimeIntegral.subst_integral,subst_agreesAt]
  exact div

#print axioms cleared_table_at
#print axioms cleared_at_one
#print axioms rational_trace_agreement

end LeanProofs.IPRA.Algebra.FiniteSeries
