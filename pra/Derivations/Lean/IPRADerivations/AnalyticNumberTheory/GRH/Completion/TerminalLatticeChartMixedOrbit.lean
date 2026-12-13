import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotProbe

/-! A single precision for the entire charged orbit. Compute the
length using the original Hankel matrix, even when the pure moments
are observed on a longer table. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeChart (subst_firstIntegral subst_tracks)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk subst_walk)
open TerminalLatticeDescent (probes sample subst_sample loss subst_loss)

def cut (p C m : PTm n) := succ (succ (m*loss p C m))
def orbit (X m j : PTm n) := walk X (unit m) m j

def stage : PTm 2 := demand (orbit (fstT (var 1)) (sndT (var 1)) (var 0)) (sndT (var 1))
def charge (X m L : PTm n) := ap2 (sumF stage) L (pairT X m)
def readings (p B X m L D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ test (Syn.shift p) (Syn.shift B)
    (orbit (Syn.shift X) (Syn.shift m) (var 0)) (Syn.shift m) (Syn.shift D))

ipra_subst cut [subst_loss]
ipra_subst orbit [subst_walk,subst_unit]
ipra_subst charge
ipra_subst readings [Syn.subst_shift,Syn.shift_subst]

theorem paid (X m L j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (demand (orbit X m j) m) (charge X m L) := by
  have e : Γ ⊢[PRAAx] inst2 stage j (pairT X m) ≐ demand (orbit X m j) m := by
    ipra_eval [stage]
  exact le_congr e (.eqRefl _) (term_le_sum stage hj)

theorem measured (p B T C X m N D : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hC : Γ ⊢[PRAAx] C ≐ hankel T m)
    (hN : Γ ⊢[PRAAx] le (m+m) N) (e : Γ ⊢[PRAAx] tracks B T m N D)
    (pay : Γ ⊢[PRAAx] le (charge X m (cut p C m)) D)
    (w : Γ ⊢[PRAAx] readings p B X m (cut p C m) D) :
    Γ ⊢[PRAAx] probes p C X m := by
  unfold probes
  ipra_enter [hj] with [hb,hC,hN,e,pay,w] using [subst_loss,subst_firstIntegral,subst_sample,subst_tracks]
  ipra_scope j sh Δ shifting [p,B,T,C,X,m,N,D]
  ipra_specialize w at j as a with [hj] using [readings]
  have u := paid X' m' (cut p' C' m') j hj
  ipra_rw [hC] using [subst_firstIntegral,subst_sample]
  exact row _ _ _ _ _ _ _ hb hN e (le_trans u pay) a

#print axioms measured

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
