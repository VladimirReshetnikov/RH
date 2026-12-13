import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftChoice

/-! Parameters for the finite transform. Only the evaluation factor
of the two-index sum sees the padded word. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (column subst_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basis (p F S H Q A l w : PTm n) :=
  visibleNat (entry (liftMul p F S H A (wordBasis p F S H Q w)) l)
ipra_subst basis

def fixedData (p F S H Q A l J c U : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT Q A) (pairT (pairT l J) (pairT c U)))
ipra_subst fixedData

def factorBody : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let d := fstT (sndT (var 2))
  let e := fstT (sndT (sndT (var 2)))
  let f := sndT (sndT (sndT (var 2)))
  let z := basis (fstT a) (sndT a) (fstT b) (sndT b) (fstT d) (sndT d) (fstT e) (var 0)
  let t := left (fstT a) (sndT e) (fstT f) (sndT a) (var 0) (sndT f)
  qmul z (choiceProduct scalarBody (succ (sndT f)) (fstT d) (var 1) t)

def fullData (d D B v m Q : PTm n) := pairT d (pairT (right D B v) (pairT m Q))
ipra_subst fullData

def square : PTm 3 :=
  let t := sndT (var 2)
  qmul (inst3 factorBody (var 0) (var 1) (fstT (var 2)))
    (choiceProduct valueBody (fstT (sndT t)) (sndT (sndT t)) (var 1) (fstT t))

def weight (d F Q u : PTm n) := column factorBody u (pw F Q) d
ipra_subst weight



end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
