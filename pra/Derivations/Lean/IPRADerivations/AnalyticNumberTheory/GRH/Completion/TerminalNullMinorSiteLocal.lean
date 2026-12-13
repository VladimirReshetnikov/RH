import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteExpansion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalZeroTail

/-! Use the exact diagram, radix and retained count stored at each site of the family network. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid subst_fillingValid)
open TerminalBorderingColumns (subst_columnCount)
open TerminalSourceFamilyTable (subst_profile)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalDiagramRadix (subst_diagramRadix)
open TerminalFillingPolynomialProduct (subst_fillingValue)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagram (D s : PTm n) := (tupleFamily D s).diagram
def count (D s : PTm n) := (tupleFamily D s).count
def radix (D s : PTm n) := (tupleFamily D s).radix
ipra_subst diagram [tupleFamily]
ipra_subst count [tupleFamily,Family.count,subst_columnCount,subst_profile]
ipra_subst radix [tupleFamily,Family.radix,Family.count,subst_diagramRadix,subst_columnCount,subst_profile]

def localValue (X D Z s : PTm n) :=
  value (entry X s) (diagram D s) (radix D s) (count D s) (entry Z s)
ipra_subst localValue

def localLeft (X D s i : PTm n) :=
  weight (entry X s) (diagram D s) (count D s) i
ipra_subst localLeft

def localRight (D Z s i : PTm n) :=
  TerminalFillingPolynomialProduct.fillingValue (retainedFilling (tupleFamily D s) i)
    (radix D s) (count D s) (entry Z s)
ipra_subst localRight [retainedFilling,tupleFamily,Family.count,subst_columnCount,subst_profile,
  subst_increasingPolynomials,subst_fillingValue,subst_radix]

def localTerm (X D Z s i : PTm n) :=
  RationalArithmetic.select (sg (monus (retainedSize D s) i)) qzero
    (qmul (localLeft X D s i) (localRight D Z s i))
ipra_subst localTerm [RationalArithmetic.subst_select,sg,subst_ap1]

theorem local_live (X D Z s i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    Γ ⊢[PRAAx] localTerm X D Z s i ≐ qmul (localLeft X D s i) (localRight D Z s i) :=
  RationalArithmetic.select_one _ _ _ (sg_lt hi)

theorem local_dead (X D Z s i : PTm n) (hi : Γ ⊢[PRAAx] le (retainedSize D s) i) :
    Γ ⊢[PRAAx] localTerm X D Z s i ≐ qzero :=
  RationalArithmetic.select_zero _ _ _ (sg_le hi)

#print axioms local_live
#print axioms local_dead

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
