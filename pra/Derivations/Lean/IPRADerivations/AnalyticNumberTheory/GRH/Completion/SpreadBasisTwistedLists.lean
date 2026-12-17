import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisDeterminantTwist
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest

/-! # Lists of determinant-twisted bases and local tests

At each class, read the colour matrices and the determinant factors
at the same index. The local test uses the square basis of its row
lattice at the given prime. Every class carries the same metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis.RationalLocalLattice (rowBasis subst_rowBasis)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalReferenceGram (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i r : PTm n}

private def listData (a b c A X m N : PTm n) :=
  pairT (pairT a (pairT b c)) (pairT (pairT A X) (pairT m N))

ipra_subst listData

private def basisBody : PTm 2 :=
  let s := fstT (var 1)
  let lists := fstT (sndT (var 1))
  let sizes := sndT (sndT (var 1))
  twistedBasis (fstT s) (fstT (sndT s)) (sndT (sndT s))
    (entry (fstT lists) (var 0)) (entry (sndT lists) (var 0)) (fstT sizes) (sndT sizes)

private def testBody : PTm 2 :=
  let s := fstT (var 1)
  let D := fstT (sndT s)
  let d := sndT (sndT s)
  let lists := fstT (sndT (var 1))
  let sizes := sndT (sndT (var 1))
  rowBasis (fstT s) (twistedTest D d (entry (fstT lists) (var 0)) (entry (sndT lists) (var 0))
    (fstT sizes) (sndT sizes)) (retainedFillingCount D d) (count D d)

def basisList (S q c A X m N r : PTm n) :=
  sequence basisBody r (listData S q c A X m N)

def testList (p D d C T m N r : PTm n) :=
  sequence testBody r (listData p D d C T m N)

def metricList (D d r : PTm n) :=
  sequence (var 1) r (metric D d)

ipra_subst basisList [subst_sequence,subst_listData]
ipra_subst testList [subst_sequence,subst_listData]
ipra_subst metricList [subst_sequence,subst_metric]

theorem basisList_at (S q c A X m N : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (basisList S q c A X m N r) i ≐
      twistedBasis S q c (entry A i) (entry X i) m N := by
  refine (sequence_decode basisBody hi).eqTrans ?_
  ipra_eval [basisBody,listData,subst_twistedBasis,subst_entry]

theorem testList_at (p D d C T m N : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (testList p D d C T m N r) i ≐
      rowBasis p (twistedTest D d (entry C i) (entry T i) m N) (retainedFillingCount D d) (count D d) := by
  refine (sequence_decode testBody hi).eqTrans ?_
  ipra_eval [testBody,listData,subst_rowBasis,subst_twistedTest,subst_entry,
    subst_retainedFillingCount,subst_count]

theorem metricList_at (D d : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (metricList D d r) i ≐ metric D d :=
  sequence_decode (var 1) hi

#print axioms basisList_at
#print axioms testList_at
#print axioms metricList_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
