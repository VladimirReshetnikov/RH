import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedInputs

/-! # One family of local partners for all primes

The two short lists already determine their inverse partners. These
partners do not have to be short. Their products with the original
lists are integral simultaneously at all primes. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode entry subst_entry)
open Primes (prime)
open Fermat (subst_prime)
open RationalDeterminantFamily (regular boundedEntries subst_regular subst_boundedEntries)
open RationalFillingAction (independent small subst_independent subst_small)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalSourceFamilyTable (columns subst_columns)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S q c A X m N J r i : PTm n}

def shortClass (S q c A X m N J : PTm n) :=
  let D := cellDiagram S q c
  let Y := byColour S A
  let d := columns S
  independent D Y d ⋏ small D Y d J ⋏ regular X m N ⋏ boundedEntries X m N J

def shortList (S q c A X m N J r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ shortClass (Syn.shift S) (Syn.shift q) (Syn.shift c)
    (entry (Syn.shift A) (var 0)) (entry (Syn.shift X) (var 0)) (Syn.shift m) (Syn.shift N) (Syn.shift J))

def partner (S q c A : PTm n) :=
  RationalFillingAction.inverse (cellDiagram S q c) (byColour S A) (columns S)

private def fillingBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  partner (fstT a) (sndT a) (fstT b) (entry (sndT b) (var 0))

private def determinantBody : PTm 2 :=
  let a := fstT (var 1)
  RationalDeterminantFamily.inverse (entry (sndT (var 1)) (var 0)) (fstT a) (sndT a)

def fillingPartners (S q c A r : PTm n) := sequence fillingBody r (pairT (pairT S q) (pairT c A))
def determinantPartners (X m N r : PTm n) := sequence determinantBody r (pairT (pairT m N) X)

ipra_subst shortClass [subst_cellDiagram,subst_columns,subst_byColour,subst_independent,subst_small,
  subst_regular,subst_boundedEntries]
ipra_subst shortList [Syn.shift_subst,Syn.subst_shift,subst_shortClass,subst_entry]
ipra_subst partner [RationalFillingAction.subst_inverse,subst_cellDiagram,subst_columns,subst_byColour]
ipra_subst fillingPartners
ipra_subst determinantPartners

theorem fillingPartners_at (S q c A : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (fillingPartners S q c A r) i ≐ partner S q c (entry A i) := by
  refine (sequence_decode fillingBody (x := pairT (pairT S q) (pairT c A)) hi).eqTrans ?_
  ipra_eval [fillingBody,subst_partner,subst_entry]

theorem determinantPartners_at (X m N : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (determinantPartners X m N r) i ≐
      RationalDeterminantFamily.inverse (entry X i) m N := by
  refine (sequence_decode determinantBody (x := pairT (pairT m N) X) hi).eqTrans ?_
  ipra_eval [determinantBody,RationalDeterminantFamily.subst_inverse,subst_entry]

theorem inputs_of_short_class (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] shortClass S q c A X m N J) :
    Γ ⊢[PRAAx] classInputs p S q c A X (partner S q c A)
      (RationalDeterminantFamily.inverse X m N) m N J := by
  dsimp only [shortClass] at h
  ipra_rcases h as ⟨a,b,x,y⟩
  exact .andI a (.andI b (.andI x (.andI y (.andI (RationalFillingAction.inverse_independent a)
    (.andI (RationalDeterminantFamily.inverse_regular x)
      (.andI (RationalFillingAction.inverse_integral hp a) (RationalDeterminantFamily.inverse_paired hp x)))))))

theorem inputs_of_short_list (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] shortList S q c A X m N J r) :
    Γ ⊢[PRAAx] listInputs p S q c A X (fillingPartners S q c A r) (determinantPartners X m N r) m N J r := by
  unfold listInputs
  ipra_enter [hi] with [hp] using [subst_prime,subst_classInputs,subst_fillingPartners,
    subst_determinantPartners,subst_entry]
  ipra_scope i sh Δ shifting [S,q,c,A,X,m,N]
  ipra_rw [fillingPartners_at S' q' c' A' hi,determinantPartners_at X' m' N' hi] using [subst_classInputs]
  exact inputs_of_short_class hp (h.allOpen.wk.impE hi)

#print axioms inputs_of_short_class
#print axioms inputs_of_short_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
