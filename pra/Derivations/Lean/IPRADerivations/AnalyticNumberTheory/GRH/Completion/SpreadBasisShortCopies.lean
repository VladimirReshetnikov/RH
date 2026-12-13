import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClasses

/-! Repeating on independent classes does not increase the absolute
entry bound. Off the diagonal, the inserted zeros are integral as well. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SourceCoefficientReductionIntegralCoefficients (coefficient_table_integral)
open TerminalDiagramRadix (diagramRadix)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionIntegerReading (integral integral_congr integral_zero subst_integral)
open SourceCoefficientReductionPivotMember (heightTotal)
open SpreadNeighborRepeatedColumns (copies read part)
open TerminalReferenceGram (count)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def short (z A : PTm n) : Fm PTm n := integral z ⋏ bounded z A one

ipra_subst short [subst_integral,subst_bounded]

theorem transport {z z' A : PTm n} (e : Γ ⊢[PRAAx] z ≐ z') (h : Γ ⊢[PRAAx] short z' A) :
    Γ ⊢[PRAAx] short z A :=
  .andI (integral_congr e.eqSymm h.andE₁)
    (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) h.andE₂)

theorem copied_at (Z k s r i j A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (k*r)) (hj : Γ ⊢[PRAAx] lt j (s*r))
    (h : (Γ ⊢[PRAAx] lt (rem i k) k) → (Γ ⊢[PRAAx] lt (rem j s) s) →
      (Γ ⊢[PRAAx] short (cell Z (rem i k) (rem j s)) A)) :
    Γ ⊢[PRAAx] short (cell (copies Z k s r) i j) A := by
  have hk := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hi))
  have hs := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hj))
  have hz := h (div_mod_at hk).andE₂ (div_mod_at hs).andE₂
  refine transport (read Z k s hi hj) ?_
  unfold part
  exact .orE (eq_or_ne (quo i k) (quo j s))
    (transport (sel_one (eqb_of_eq Prf.hyp0)) hz.wk)
    (transport (sel_zero (eqb_of_ne Prf.hyp0)) (.andI integral_zero (zero_bound _)))

theorem classes_budget (D d r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (count D d*r)) (hj : Γ ⊢[PRAAx] lt j (width D d*r)) :
    Γ ⊢[PRAAx] short (cell (classColumns D d r) i j)
      (budget (entry (marked D d) (rem i (count D d))) d) := by
  refine copied_at (coefficients D d) _ _ _ _ _ _ hi hj fun a b => ?_
  have hb := Order.le_of_lt_succ b
  exact .andI (coefficient_table_integral (marked D d) (diagramRadix D d) d _ _ _ _ a hb)
    (table_bound (marked D d) (diagramRadix D d) d _ _ _ _ a hb)

theorem classes_integral (D d r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (count D d*r)) (hj : Γ ⊢[PRAAx] lt j (width D d*r)) :
    Γ ⊢[PRAAx] integral (cell (classColumns D d r) i j) :=
  (classes_budget D d r i j hi hj).andE₁

theorem classes_bound (S q c r i j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    (Γ ⊢[PRAAx] lt i (count D d*r)) → (Γ ⊢[PRAAx] lt j (width D d*r)) →
    (Γ ⊢[PRAAx] short (cell (classColumns D d r) i j) (pw q (heightTotal S c))) := by
  intro D d hi hj
  exact copied_at _ _ _ _ _ _ _ hi hj (short_cell S q c _ _ hc ht)

#print axioms transport
#print axioms copied_at
#print axioms classes_budget
#print axioms classes_integral
#print axioms classes_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
