import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationRecords

/-! State the local hypothesis on a completed interpolation row. Only the whole row has to agree at the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalFubini (rowSumBody row_sum_at rowBody row_entry columnBody column_entry
  columnSumBody column_sum_at columnFirst rowFirst fubini subst_column subst_row)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorLift (scalarBody scalar_at factorBody factor_at basis subst_basis
  fixedData subst_fixedData points subst_points point_at subst_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (X D s u : PTm n) :=
  MinorSite.value (entry X s) (MinorSite.diagram D s) (MinorSite.radix D s)
    (MinorSite.count D s) (gridPoint u)
ipra_subst observation [MinorSite.subst_value,MinorSite.subst_diagram,
  MinorSite.subst_radix,MinorSite.subst_count]

def interpolationData (W j U X D s : PTm n) :=
  pairT (pairT W (pairT j U)) (pairT X (pairT D s))
ipra_subst interpolationData

def interpolationBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  qmul (MinorLift.kernel (fstT a) (fstT (sndT a)) (sndT (sndT a)) (var 0))
    (observation (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0))

def interpolation (W j U X D s : PTm n) :=
  GaussianRationalFiniteSum.sum interpolationBody (succ U) (interpolationData W j U X D s)
ipra_subst interpolation [GaussianRationalFiniteSum.subst_sum]

theorem interpolation_body_at (W j U X D s u : PTm n) :
    Γ ⊢[PRAAx] inst2 interpolationBody u (interpolationData W j U X D s) ≐
      qmul (MinorLift.kernel W j U u) (observation X D s u) := by
  simp only [inst2,interpolationBody,interpolationData,subst_qmul,MinorLift.subst_kernel,
    subst_observation,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT W (pairT j U)) (pairT X (pairT D s))
  have b := snd_pair (Γ := Γ) (pairT W (pairT j U)) (pairT X (pairT D s))
  refine qmul_congr ?_ ?_
  · ipra_congr (MinorLift.kernel (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [a.fstE,a.sndE.fstE,a.sndE.sndE,.eqRefl u] using [MinorLift.subst_kernel]
  · ipra_congr (observation (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [b.fstE,b.sndE.fstE,b.sndE.sndE,.eqRefl u] using [subst_observation]

def rowAgrees (p k F J c U T X D s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift F) ⟶ qAgrees (Syn.shift p) (Syn.shift k)
    (visibleNat (entry (entry (Syn.shift T) (Syn.shift s)) (var 0)))
    (interpolation (siteWeight (Syn.shift p) (Syn.shift J) (Syn.shift c) (Syn.shift s)) (var 0) (Syn.shift U)
      (Syn.shift X) (Syn.shift D) (Syn.shift s)))
ipra_subst rowAgrees [Syn.subst_shift,Syn.shift_subst,subst_qAgrees,subst_visibleNat,subst_siteWeight]

def rowsAgree (p k F Q J c U T X D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ rowAgrees (Syn.shift p) (Syn.shift k)
    (Syn.shift F) (Syn.shift J) (Syn.shift c) (Syn.shift U) (Syn.shift T)
    (Syn.shift X) (Syn.shift D) (var 0))
ipra_subst rowsAgree [Syn.subst_shift,Syn.shift_subst]

theorem rows_at (p k F Q J c U T X D s j : PTm n)
    (rows : Γ ⊢[PRAAx] rowsAgree p k F Q J c U T X D)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j F) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (entry T s) j))
      (interpolation (siteWeight p J c s) j U X D s) := by
  have h : Γ ⊢[PRAAx] rowAgrees p k F J c U T X D s := by
    ipra_elim rows at s with [hs] using [rowsAgree,subst_rowAgrees]
  ipra_elim h at j with [hj] using [rowAgrees,subst_qAgrees,subst_visibleNat,subst_entry,
    subst_interpolation,subst_siteWeight]

#print axioms interpolation_body_at
#print axioms rows_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
