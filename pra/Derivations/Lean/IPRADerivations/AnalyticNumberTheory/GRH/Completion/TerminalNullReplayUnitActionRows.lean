import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionLabel

/-! Bounded labels in the direction block supply both the indicator rows
and their degree bounds at the physical site. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (unitDirections unitValues labelsBounded unitData subst_unitData unitBody unitSum unit_body_at)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialMinor (exponentAt subst_exponentAt scalarTable subst_scalarTable scalar_at)
open MinorSite (siteValues subst_siteValues site_values_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData
  scalarBody scalar_body_at scalar_dot_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labeledRow (F m Y k B W E r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    le (Syn.shift W * exponentAt (Syn.shift E) (Syn.shift r) (var 0) (Syn.shift k)) (Syn.shift B) ⋏
    cell (Syn.shift Y) (Syn.shift k) (var 0) ≐ coordinateVector (Syn.shift F)
      (Syn.shift W * exponentAt (Syn.shift E) (Syn.shift r) (var 0) (Syn.shift k)))
ipra_subst labeledRow [Syn.subst_shift,Syn.shift_subst]

def labeledRows (F m Y h B W E r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ labeledRow (Syn.shift F) (Syn.shift m) (Syn.shift Y)
    (var 0) (Syn.shift B) (Syn.shift W) (Syn.shift E) (Syn.shift r))
ipra_subst labeledRows [Syn.subst_shift,Syn.shift_subst]

theorem labeled_at (F m Y h B W E r k : PTm n)
    (rows : Γ ⊢[PRAAx] labeledRows F m Y h B W E r) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] labeledRow F m Y k B W E r := by
  ipra_elim rows at k with [hk] using [labeledRows,subst_labeledRow]

theorem directions_of_label (F m Y k B W E r : PTm n)
    (row : Γ ⊢[PRAAx] labeledRow F m Y k B W E r) (fit : Γ ⊢[PRAAx] lt B F) :
    Γ ⊢[PRAAx] unitDirections labelBody F m Y k (labelData W E r k) := by
  unfold unitDirections
  ipra_enter [ha] with [fit] using [subst_coordinateVector,subst_labelData,subst_cell]
  have cell := row.allOpen.wk.impE ha
  ipra_rw [label_body_at] using [subst_coordinateVector]
  exact .andI (lt_of_le_of_lt cell.andE₁ fit) cell.andE₂

theorem bounded_of_label (F m Y k B W E r : PTm n)
    (row : Γ ⊢[PRAAx] labeledRow F m Y k B W E r) :
    Γ ⊢[PRAAx] labelsBounded labelBody m (labelData W E r k) B := by
  unfold labelsBounded
  ipra_enter [ha] using [subst_labelData]
  exact le_congr (label_body_at _ _ _ _ _).eqSymm (.eqRefl _) (row.allOpen.wk.impE ha).andE₁

#print axioms labeled_at
#print axioms directions_of_label
#print axioms bounded_of_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
