import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientProgram
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.GaussianTaylorRows
import IPRADerivations.Core.EvalTactics

/-!
# The compiled finite quartic Taylor coefficient table

The table is the original length-and-stack sequence code. The entry
at storage index i is the scheduled Gaussian-rational coefficient of
degree N-1-i. This is the order consumed by the polynomial Horner and
deflation programs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open QuarticTaylorCoefficientProgram (scheduledCoefficient scheduledCoefficientF
  scheduled_coefficient_at scheduled_coefficient_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (N m J s : PTm n) : PTm n := GaussianTaylorRows.data N m J s

def row (N m J s i : PTm n) : PTm n := GaussianTaylorRows.row scheduledCoefficientF N m J s i

def body : PTm 2 := GaussianTaylorRows.body scheduledCoefficientF

/-- Exactly N rows, with degrees decreasing from N-1 to zero. -/
def table (N m J s : PTm n) : PTm n := GaussianTaylorRows.table scheduledCoefficientF N m J s

def tableF : PR 4 :=
  PTm.toPR (table (var 0) (var 1) (var 2) (var 3) : PTm 4)

ipra_subst data [GaussianTaylorRows.subst_data]
ipra_subst row [GaussianTaylorRows.subst_row]
ipra_subst table [GaussianTaylorRows.subst_table]

theorem body_at (N m J s i : PTm n) : Γ ⊢[PRAAx]
    inst2 body i (data N m J s) ≐ row N m J s i :=
  GaussianTaylorRows.body_at scheduledCoefficientF N m J s i

theorem table_at (N m J s : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app tableF ![N,m,J,s] ≐ table N m J s := by
  ipra_eval [tableF]

theorem table_length (N m J s : PTm n) : Γ ⊢[PRAAx] length (table N m J s) ≐ N :=
  GaussianTaylorRows.table_length scheduledCoefficientF N m J s

/-- The stored row is the literal application of the previously compiled
coefficient program. -/
theorem lookup (N m J s i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (table N m J s) i ≐ row N m J s i :=
  GaussianTaylorRows.lookup scheduledCoefficientF N m J s i hi

/-- The same lookup specifies the coefficient of a given retained degree. -/
theorem lookup_degree (N m J s j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (table N m J s) (monus N (succ j)) ≐
      scheduledCoefficient m J s j :=
  (GaussianTaylorRows.lookup_degree scheduledCoefficientF N m J s j hj).eqTrans
    (scheduled_coefficient_at m J s j)

private theorem scheduled_canonical : GaussianTaylorRows.canonicalEvaluator scheduledCoefficientF :=
  fun m J s j => canonical_congr (scheduled_coefficient_at m J s j) (scheduled_coefficient_canonical m J s j)

theorem entry_canonical (N m J s i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] canonical (entry (table N m J s) i) :=
  GaussianTaylorRows.entry_canonical _ scheduled_canonical N m J s i hi

theorem table_canonical (N m J s : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (table N m J s) :=
  GaussianTaylorRows.table_canonical _ scheduled_canonical N m J s

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientTable
