import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegerRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient

/-! # Reading scalar columns of rational coefficient tables

Projection keeps the row order. Shape is automatic even for an
out-of-range projection. Integrality uses a bound on the column. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSourceRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length entry_congr)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows integer_row_at)
open CyclotomicRowsIntegerScalars (integer_entry_at denominator_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicAction (integer_singleton)

export TerminalVacuumCyclotomicAffineRows (scalarRow subst_scalarRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarBody : PTm 2 := scalarRow (entry (entry (fstT (var 1)) (var 0)) (sndT (var 1)))
def component (T m s : PTm n) := sequence scalarBody m (pairT T s)

ipra_subst component

private theorem component_row (T m s i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (component T m s) i ≐ scalarRow (entry (entry T i) s) := by
  refine (sequence_decode scalarBody hi).eqTrans ?_
  ipra_eval [scalarBody,subst_scalarRow,subst_entry]

theorem component_entry (T m s i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (entry (component T m s) i) zero ≐ entry (entry T i) s := by
  refine (entry_congr (component_row T m s i hi) (.eqRefl zero)).eqTrans ?_
  simpa only [scalarRow,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,one] using
    (sequence_decode (Γ := Γ) (var 1) (x := entry (entry T i) s) (Common.one_le_succ zero))

theorem component_shape (T m s : PTm n) :
    Γ ⊢[PRAAx] rowShape (component T m s) m zero := by
  unfold rowShape
  ipra_enter [hi] using [subst_component,subst_length,subst_entry]
  ipra_scope i sh Δ
  exact (congrFst (component_row (sh T) (sh m) (sh s) i hi)).eqTrans (sequence_length _ _ _)

theorem integer_component {T m c s : PTm n} (h : Γ ⊢[PRAAx] integerRows T m c)
    (hs : Γ ⊢[PRAAx] le s c) :
    Γ ⊢[PRAAx] integerRows (component T m s) m zero := by
  unfold integerRows
  ipra_enter [hi] with [h,hs] using [subst_component,subst_integerRows]
  exact integer_singleton ((denominator_congr (component_entry _ _ _ _ hi)).eqTrans
    (integer_entry_at _ _ _ (integer_row_at _ _ _ _ h hi) (Order.lt_succ_of_le hs)))

def constantRows (T P : PTm n) := component T (phi P) one
def basisRows (T P : PTm n) := component T (phi P) zero

theorem integer_components {T P : PTm n} (h : Γ ⊢[PRAAx] integerRows T (phi P) one) :
    Γ ⊢[PRAAx] integerRows (constantRows T P) (phi P) zero ⋏ integerRows (basisRows T P) (phi P) zero :=
  .andI (integer_component h (le_refl _)) (integer_component h (zero_le _))

#print axioms component_entry
#print axioms component_shape
#print axioms integer_component
#print axioms integer_components

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticSourceRows
