import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScaleWeight

/-! Bind the first slot in the full pairwise test inside iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open LiftDual (flipMatrix subst_flipMatrix)
open GaussianRationalRowIndependence (transpose_lookup)
open GradeBudget (index partner)
open SiteRead (unitInput)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open GradeBudget (labels tariffs opposite expense item fits both_ends)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def extend : FamilyNetwork (n+1) :=
  ⟨Syn.shift a.records, Syn.shift a.p, Syn.shift a.J, Syn.shift a.S, Syn.shift a.m, Syn.shift a.N,
    Syn.shift a.r, Syn.shift a.Q, Syn.shift a.marks, Syn.shift a.counts, Syn.shift a.forward,
    Syn.shift a.inverse, Syn.shift a.edges⟩

def sourceRows (H b s r : PTm n) := restricted a H (tariffsAt a b) b s r

theorem all_pairs (H b D I e s r j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (hj : Γ ⊢[PRAAx] lt j (slotCount a.Q b))
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] pairGrades a.p a.degree a.S H (entry a.edges e) (sourceRows a H b s r)
      (sourceRows a H b (partner a e s) r) (slotCount a.Q b) j a.m l (pw a.p a.J) D I
      (gradesAt a b I) := by
  unfold pairGrades
  ipra_enter [hi] with [hp,hI,hb,perm,lim,he,hs,hr,hj,hl] using
    [subst_prime,subst_slotCount,FamilyNetwork.permutation,subst_routes,
      FamilyNetwork.limited,subst_boundedEdges,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      gradesAt,subst_padded,residual,GradeBudget.labels,GradeBudget.subst_grades,MinorBudget.rows,
      subst_table,MinorBudget.net,subst_networkData,tariffsAt,GradeBudget.tariffs,GradeBudget.subst_neighbors,
      GradeBudget.opposite,GradeBudget.subst_envelope,sourceRows,restricted,subst_strip,transposeInput,
      subst_flipMatrix,network,subst_coefficients,unitInput,subst_unitTable,subst_volume,
      ReplaySource.replayTables,ReplaySource.subst_tables,ReplaySource.subst_powers,FamilyNetwork.directions,
      subst_radixNetwork,subst_tupleRadices,GradeBudget.partner,subst_entry,pw]
  ipra_scope i sh Δ shifting [H,b,D,I,e,s,r,j,l]
  exact every_test (extend a) H' b' D' I' e' s' r' i j' l' hp hI hb perm lim he hs hr hi hj hl

#print axioms all_pairs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
