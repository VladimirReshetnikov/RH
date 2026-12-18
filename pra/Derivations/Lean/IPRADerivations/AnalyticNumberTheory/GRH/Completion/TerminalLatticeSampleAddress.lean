import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSelection
import IPRADerivations.Foundations.DivisionBounds

/-! Read one address of the compiled sample directly. The quotient
selects the class and the remainder selects a coordinate. Only
the early columns require a translate packet. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (select_one select_zero)
open TerminalGeneratorCoordinate (projected subst_projected)
open TerminalGeneratorReference (reference referenceClasses at_reference subst_referenceClasses)
open TerminalReferenceGram (coordinates coordinate_at subst_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (W P d i c k v G X r : PTm n)

def addressTable :=
  coordinates (referenceClasses (family W P c k v G X r) d i c k v G X r) c k v

ipra_subst addressTable [subst_coordinates,subst_referenceClasses,subst_family]

theorem class_lt {k c t : PTm n} (ht : Γ ⊢[PRAAx] lt t (k*c)) :
    Γ ⊢[PRAAx] lt (quo t k) c :=
  (rectangle_bounds c k t (lt_congr (.eqRefl _) (mul_comm _ _) ht)).andE₁

theorem slot_lt {k c t : PTm n} (ht : Γ ⊢[PRAAx] lt t (k*c)) :
    Γ ⊢[PRAAx] lt (rem t k) k :=
  (rectangle_bounds c k t (lt_congr (.eqRefl _) (mul_comm _ _) ht)).andE₂

theorem address_at (t j : PTm n) (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (addressTable W P d i c k v G X r) t j ≐
      reference (column W (cell P (quo t k) j) k G X r j) d i (rem t k) G X r j := by
  refine (coordinate_at _ _ _ _ _ _ ht hj).eqTrans
    ((at_reference _ _ _ _ _ _ _ _ _ _ _ _ (class_lt ht) (slot_lt ht) hj).eqTrans ?_)
  ipra_rw [column_at W P c k v G X r _ j (class_lt ht) hj] using [TerminalGeneratorReference.subst_reference]

theorem primary_address (t j U : PTm n) (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j v)
    (first : Γ ⊢[PRAAx] lt j r) (a : Γ ⊢[PRAAx] cell P (quo t k) j ≐ U) :
    Γ ⊢[PRAAx] cell (addressTable W P d i c k v G X r) t j ≐
      projected (selected W U k G X) d i (rem t k) G X := by
  refine (address_at _ _ _ _ _ _ _ _ _ _ _ _ ht hj).eqTrans ?_
  have h := Common.sg_of_one_le (Common.one_le_monus_of_lt j r first)
  unfold reference column
  refine (select_one _ _ _ h).eqTrans ?_
  ipra_rw [select_one _ _ _ h,a] using [subst_selected,subst_projected]

theorem extra_address (t j U : PTm n) (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j v)
    (last : Γ ⊢[PRAAx] le r j) (a : Γ ⊢[PRAAx] cell P (quo t k) j ≐ U) :
    Γ ⊢[PRAAx] cell (addressTable W P d i c k v G X r) t j ≐
      TerminalGeneratorCoordinate.direct (direct W U k G) d i (rem t k) G := by
  refine (address_at _ _ _ _ _ _ _ _ _ _ _ _ ht hj).eqTrans ?_
  have h := (Common.congrSg last).eqTrans Signum.sg_zero
  unfold reference column
  refine (select_zero _ _ _ h).eqTrans ?_
  ipra_rw [select_zero _ _ _ h,a] using [subst_direct,TerminalGeneratorCoordinate.subst_direct]

#print axioms class_lt
#print axioms slot_lt
#print axioms address_at
#print axioms primary_address
#print axioms extra_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
