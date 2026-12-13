import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadRealization

/-! The selected source row is the column of the lifted block and the
row of the Gaussian minor. Evaluating a block entry therefore reads
the transposed entry of the minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open MinorSubst (minorMatrix subst_minorMatrix minor_cell)
open MinorSite (siteValues subst_siteValues)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action_cell (p F S H Q b m d z Y s V W E r t j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (slot : Γ ⊢[PRAAx] slotRecord Q b s V)
    (fit : Γ ⊢[PRAAx] le (sndT V) m)
    (hj : Γ ⊢[PRAAx] lt j (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V))
    (rows : Γ ⊢[PRAAx] unitDirections labelBody F m Y k (labelData W (entry E s) r k)) :
    let R := ReplaySource.block p F S H Y (unitValues p F H Q b m d z) b m s (fstT V) (sndT V)
    let A := entry (powerSites (succ d) (visibleNat z) Q b m) s
    let L := entry (siteValues E r m Q (visibleNat (pw t W))) s
    Γ ⊢[PRAAx] qAgrees p (succ H) (visibleNat (value F (cell R k j) t))
      (cell (minorMatrix A L m V) j k) := by
  intro R A L
  have hi : Γ ⊢[PRAAx] lt (entry (fstT V) j) b := by
    ipra_elim slot.andE₂.andE₂ at j with [hj] using [labelRange,subst_entry]
  have eval := value_dot labelBody p F S H Q b m d z Y s (entry (fstT V) j) k
    (labelData W (entry E s) r k) t hp slot.andE₁ hi rows
  have cell := ReplaySource.block_at p F S H Y (unitValues p F H Q b m d z) b m s
    (fstT V) (sndT V) k j hp hk hj
  unfold R
  ipra_rw [cell] using [subst_value,subst_visibleNat,subst_qAgrees]
  exact q_agree_congr (.eqRefl _) ((power_site W E r k m t A _ Q s
    (lt_of_lt_of_le hk fit) slot.andE₁).eqTrans (minor_cell A L m V j k hj hk).eqSymm) eval

theorem realize_action_cell (p F S H Q b m d z Y s V W E r t B k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (slot : Γ ⊢[PRAAx] slotRecord Q b s V)
    (fit : Γ ⊢[PRAAx] le (sndT V) m) (room : Γ ⊢[PRAAx] lt B F)
    (rows : Γ ⊢[PRAAx] labeledRows F m Y (sndT V) B W (entry E s) r)
    (hk : Γ ⊢[PRAAx] lt k (sndT V)) (hj : Γ ⊢[PRAAx] lt j (sndT V)) :
    let R := ReplaySource.block p F S H Y (unitValues p F H Q b m d z) b m s (fstT V) (sndT V)
    let A := entry (powerSites (succ d) (visibleNat z) Q b m) s
    let L := entry (siteValues E r m Q (visibleNat (pw t W))) s
    let T := transpose (minorMatrix A L m V) (sndT V) (sndT V)
    Γ ⊢[PRAAx] realizes p F H t B (cell R k j) (cell T k j) := by
  intro R A L T
  have h := labeled_at _ _ _ _ _ _ _ _ _ rows hk
  have dir := directions_of_label _ _ _ _ _ _ _ _ h room
  refine .andI ?_ (q_agree_congr (.eqRefl _) (transpose_lookup _ _ _ _ _ hk hj).eqSymm
    (action_cell p F S H Q b m d z Y s V W E r t j k hp slot fit hj hk dir))
  have hi : Γ ⊢[PRAAx] lt (entry (fstT V) j) b := by
    ipra_elim slot.andE₂.andE₂ at j with [hj] using [labelRange,subst_entry]
  unfold R
  ipra_rw [ReplaySource.block_at p F S H Y (unitValues p F H Q b m d z) b m s
    (fstT V) (sndT V) k j hp hk hj] using [subst_low]
  exact degree_dot labelBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp slot.andE₁ hi dir
    (bounded_of_label _ _ _ _ _ _ _ _ h)

#print axioms action_cell
#print axioms realize_action_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
