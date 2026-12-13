import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetDiscount

/-! Store all network prices and computed row discounts in tables
indexed by the site and height of the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowEntry : PTm 3 :=
  let z := fstT (var 2)
  let w := sndT (var 2)
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  rowCosts (fstT p) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT p) (sndT (sndT w))
    (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (sndT e) (sndT (sndT (sndT z))) (var 0) (var 1)

def rows (a : FamilyNetwork n) := table rowEntry a.Q a.N (net a)

theorem rows_at (a : FamilyNetwork n) (s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hh : Γ ⊢[PRAAx] lt h a.N) :
    Γ ⊢[PRAAx] cell (rows a) s h ≐ feesAt a s h := by
  refine (table_lookup rowEntry _ _ _ _ _ hs hh).eqTrans ?_
  unfold net feesAt
  ipra_eval [rowEntry,networkData,siteData,subst_rowCosts]

def exponentsBody : PTm 3 :=
  let d := fstT (var 2)
  discount (fstT d) (sndT d) (cell (sndT (var 2)) (var 0) (var 1)) (var 1)

def exponents (a : FamilyNetwork n) (D I : PTm n) :=
  table exponentsBody a.Q a.N (pairT (pairT (pw a.p a.J * D) I) (rows a))

theorem exponents_at (a : FamilyNetwork n) (D I s h : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hh : Γ ⊢[PRAAx] lt h a.N) :
    Γ ⊢[PRAAx] cell (exponents a D I) s h ≐ discounts a D I s h := by
  refine (table_lookup exponentsBody _ _ _ _ _ hs hh).eqTrans ?_
  unfold discounts
  ipra_rw [← rows_at a s h hs hh] using [subst_discount]
  ipra_eval [exponentsBody,subst_discount,subst_cell]

#print axioms rows_at
#print axioms exponents_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
