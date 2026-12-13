import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadCoordinate

/-! Accumulate the spaced columns of the retained polynomials with a table of left residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalFiniteSum (sum subst_sum)
open MinorSite (localLeft subst_localLeft subst_polynomial subst_degree)
open SourceEvaluation (liftedCoefficient liftedBody lifted_body_at retainedData subst_retainedData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bufferData (q J W L D s : PTm n) :=
  pairT (pairT q J) (pairT (pairT W L) (pairT D s))
ipra_subst bufferData

def bufferWeight : PTm 2 := entry (sndT (fstT (sndT (var 1)))) (var 0)

def bufferColumn (q J W D s i : PTm n) :=
  polynomialVector q J W (MinorSite.polynomial D s i) (MinorSite.degree D s i)
ipra_subst bufferColumn [subst_polynomialVector,subst_polynomial,subst_degree]

def bufferBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  bufferColumn (fstT a) (sndT a) (fstT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def buffer (q J W L D s : PTm n) :=
  weightedVector bufferWeight bufferBody q J (retainedSize D s) (bufferData q J W L D s)
ipra_subst buffer [subst_weightedVector,subst_retainedSize]

theorem buffer_weight_at (q J W L D s i : PTm n) :
    Γ ⊢[PRAAx] inst2 bufferWeight i (bufferData q J W L D s) ≐ entry L i := by
  ipra_eval [bufferWeight,bufferData,subst_entry]

theorem buffer_column_at (q J W L D s i : PTm n) :
    Γ ⊢[PRAAx] inst2 bufferBody i (bufferData q J W L D s) ≐ bufferColumn q J W D s i := by
  ipra_eval [bufferBody,bufferData,subst_bufferColumn]

def matchesLeft (p k L X D s : PTm n) :=
  Fm.all (lt (var 0) (retainedSize (Syn.shift D) (Syn.shift s)) ⟶
    qAgrees (Syn.shift p) (Syn.shift k) (visibleNat (entry (Syn.shift L) (var 0)))
      (localLeft (Syn.shift X) (Syn.shift D) (Syn.shift s) (var 0)))
ipra_subst matchesLeft [Syn.subst_shift,Syn.shift_subst,subst_retainedSize,subst_qAgrees,
  subst_visibleNat,subst_localLeft]

#print axioms buffer_weight_at
#print axioms buffer_column_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
