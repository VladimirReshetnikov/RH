import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonTrace

/-! Read all the local tests from the same monic table. Include
both halves of its constant rational in the range, so a prime
above the original gain range may carry a signed correction.
The exponent table uses the factorial scale of the slopes times
the degree, as required by the local average. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open Products (fact)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalSupMetric (numeratorOf denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingMean (rows)
open TerminalEmbeddingSource (fees packets)
open TerminalGainPrice (at_variable)
open TerminalNewtonSum (path width)
open TerminalNewtonTrace (slopes checked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extra (q : PTm n) := succ (denominatorOf q+zabs (numeratorOf q))

def probes (P L : PTm 1) (B : PTm 2) (a E : ZB) (m N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let y := pairT (var 0) (Syn.shift x)
    path B (Syn.shift m) y ⋏
    rows (slopes P L B) E (width B) (Syn.shift m) y
      (ZT.ofNat (fact (scalarAt L (Syn.shift x)))*a.val (var 0) (Syn.shift x)))

theorem cover (q N : PTm n) : Γ ⊢[PRAAx] lt (denominatorOf q) (N+extra q) :=
  le_trans (Order.succ_le_succ (le_add_right _ _)) (le_add_left _ _)

private theorem fact_at (L : PTm 1) (x : PTm n) :
    scalarAt (fact L) x = fact (scalarAt L x) := by
  simp only [scalarAt,fact,subst_ap2,PTm.subst_zero]

theorem at_all (P L m : PTm 1) (B : PTm 2) (a E : ZB) (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le (scalarAt m x) (scalarAt L x))
    (monic : Γ ⊢[PRAAx] entry (scalarAt P x) (scalarAt m x) ≐ scalarOne)
    (h : Γ ⊢[PRAAx] probes P L B a E (scalarAt m x) N x) :
    Γ ⊢[PRAAx] packets a (slopes P L B) E (width B) m (fact L)
      (entry (scalarAt P x) zero) N x := by
  unfold packets
  ipra_enter [hi,hp] with [hm,monic] using [subst_scalarAt,subst_entry,subst_scalarOne]
  ipra_scope p sh Δ shifting [x]
  have probe := (h.allOpen.wk.wk.impE hi).impE hp
  simp only [Syn.shift,subst_scalarAt] at probe
  rw [fact_at]
  exact checked P L B E (scalarAt m x') p x' (a.val p x') hp hm monic probe.andE₁ probe.andE₂

variable {Δ : List (Fm PTm 1)}

theorem tests (P L m : PTm 1) (B : PTm 2) (a E : ZB) (N C : PTm 1)
    (hm : Δ ⊢[PRAAx] le m L) (monic : Δ ⊢[PRAAx] entry P m ≐ scalarOne)
    (h : Δ ⊢[PRAAx] probes P L B a E m (N+extra (entry P zero)) (var 0)) :
    Δ ⊢[PRAAx] TerminalCorrectedGain.tests a (fees E (width B) m) (m*fact L)
      (entry P zero) (m*fact L) m (N+extra (entry P zero)) C (var 0) := by
  have all := at_all (Γ := Δ) P L m B a E (N+extra (entry P zero)) (var 0)
  have signed := TerminalEmbeddingSource.tests (Γ := Δ) a (slopes P L B) E (width B)
    m (fact L) (entry P zero) (N+extra (entry P zero)) C (var 0) (cover _ _)
  simp only [at_variable] at all signed
  exact signed (all hm monic h)

#print axioms tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSource
