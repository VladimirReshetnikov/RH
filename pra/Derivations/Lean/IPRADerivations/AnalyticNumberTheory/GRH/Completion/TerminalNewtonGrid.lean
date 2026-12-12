import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonSource

/-! The monic coefficient table now determines all the vertices,
multiplicities and valuation slots. The input for each prime consists
only of the estimates on the occupied slots. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Products (fact)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPrimeValuation (nonzero subst_nonzero)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingCost (lift)
open TerminalEmbeddingMean (rows)
open TerminalEmbeddingSource (fees)
open TerminalGainPrice (at_variable)
open TerminalNewtonPath (walk subst_walk start finish ordered)
open TerminalNewtonSource (extra probes)
open TerminalNewtonSum (path width)
open TerminalNewtonTrace (slopes)
open private read_lift from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingCost
open private one_value from IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vertices (P m : PTm 1) : PTm 2 :=
  walk (scalarAt (lift P) (var 1)) (fstT (var 1)) (scalarAt (lift m) (var 1)) (var 0)

theorem read (P m : PTm 1) (p i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (vertices P m) i (pairT p x) ≐
      walk (scalarAt P x) p (scalarAt m x) i := by
  simp only [vertices,inst2,subst_walk,subst_scalarAt,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (walk (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [read_lift P p x,fst_pair p x,read_lift m p x,.eqRefl i] using [subst_walk]

theorem valid (P m : PTm 1) (p x : PTm n)
    (h0 : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) zero))
    (hm : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) (scalarAt m x))) :
    Γ ⊢[PRAAx] path (vertices P m) (scalarAt m x) (pairT p x) := by
  unfold path
  refine .andI ((read _ _ _ _ _).eqTrans (start _ _ _))
    (.andI ((read _ _ _ _ _).eqTrans (finish _ _ _ h0 hm)) ?_)
  ipra_enter [hi] with [h0,hm] using [subst_scalarAt,subst_pairT,subst_entry,subst_nonzero]
  ipra_scope i sh Δ shifting [p,x]
  have h := ordered _ p' _ i hi h0 hm
  have now := read (Γ := Δ) P m p' i x'
  have later := read (Γ := Δ) P m p' (succ i) x'
  exact .andI (le_congr now.eqSymm later.eqSymm h.andE₁)
    (le_congr later.eqSymm (.eqRefl _) h.andE₂)

def prices (P L m : PTm 1) (a E : ZB) (N x : PTm n) : Fm PTm n :=
  let B := vertices P m
  .all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    rows (slopes P L B) E (width B) (scalarAt m (Syn.shift x)) (pairT (var 0) (Syn.shift x))
      (ZT.ofNat (fact (scalarAt L (Syn.shift x)))*a.val (var 0) (Syn.shift x)))

theorem inspected (P L m : PTm 1) (a E : ZB) (N x : PTm n)
    (h0 : Γ ⊢[PRAAx] nonzero (entry (scalarAt P x) zero))
    (hm : Γ ⊢[PRAAx] entry (scalarAt P x) (scalarAt m x) ≐ scalarOne)
    (h : Γ ⊢[PRAAx] prices P L m a E N x) :
    Γ ⊢[PRAAx] probes P L (vertices P m) a E (scalarAt m x) N x := by
  unfold probes
  ipra_enter [hi,hp] with [h0,hm] using [subst_entry,subst_nonzero,subst_scalarOne,subst_scalarAt]
  have right := (one_value _ hp).andE₁
  ipra_rw [← hm] at right using [subst_nonzero]
  exact .andI (valid P m _ _ h0 right) ((h.allOpen.wk.wk.impE hi).impE hp)

variable {Δ : List (Fm PTm 1)}

theorem tests (P L m : PTm 1) (a E : ZB) (N C : PTm 1)
    (h0 : Δ ⊢[PRAAx] nonzero (entry P zero))
    (hm : Δ ⊢[PRAAx] entry P m ≐ scalarOne)
    (hL : Δ ⊢[PRAAx] le m L)
    (h : Δ ⊢[PRAAx] prices P L m a E (N+extra (entry P zero)) (var 0)) :
    Δ ⊢[PRAAx] TerminalCorrectedGain.tests a (fees E (width (vertices P m)) m) (m*fact L)
      (entry P zero) (m*fact L) m (N+extra (entry P zero)) C (var 0) := by
  have sample := inspected (Γ := Δ) P L m a E (N+extra (entry P zero)) (var 0)
  simp only [at_variable] at sample
  exact TerminalNewtonSource.tests P L m _ a E N C hL hm (sample h0 hm h)

#print axioms tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonGrid
