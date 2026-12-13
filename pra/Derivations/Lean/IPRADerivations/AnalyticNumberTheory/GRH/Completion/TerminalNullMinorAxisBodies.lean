import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisCell

/-! Read the determinant and scalar products from the same site inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)
open MinorSite (subst_diagram subst_count subst_radix subst_valid subst_value subst_programData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (T D Z : PTm n) := pairT T (pairT D Z)
ipra_subst data

def directionBody : PTm 2 :=
  let s := var 0
  let D := fstT (sndT (var 1))
  direction (entry (fstT (var 1)) s) (MinorSite.radix D s)
    (entry (sndT (sndT (var 1))) s) (MinorSite.count D s)

def factorBody : PTm 2 :=
  let s := var 0
  factor (entry (fstT (var 1)) s) (MinorSite.count (fstT (sndT (var 1))) s)

def directions (T D Z Q : PTm n) := qprod directionBody Q (data T D Z)
ipra_subst directions

def factors (T D Q : PTm n) := qprod factorBody Q (data T D zero)
ipra_subst factors

theorem direction_at (T D Z s : PTm n) :
    Γ ⊢[PRAAx] inst2 directionBody s (data T D Z) ≐
      direction (entry T s) (MinorSite.radix D s) (entry Z s) (MinorSite.count D s) := by
  ipra_eval [directionBody,data,subst_direction,subst_radix,subst_count,subst_entry]

theorem factor_at (T D Z s : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody s (data T D Z) ≐ factor (entry T s) (MinorSite.count D s) := by
  ipra_eval [factorBody,data,subst_factor,subst_count,subst_entry]

#print axioms direction_at
#print axioms factor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
