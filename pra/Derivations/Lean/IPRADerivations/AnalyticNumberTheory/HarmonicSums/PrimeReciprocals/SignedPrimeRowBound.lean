import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDeterminantCharges
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBalancedRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeClearedFamily

/-! # Order the indexed prices from prime-wise determinant charges

The indexed bound compares costs on one fixed logarithm column. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.SignedBlocks (subst_zle)
open Fermat (subst_prime)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} {N m : PTm 1} {A B : ZB}

def rowBoundAt {n : ℕ} (A B : ZB) (m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ Primes.prime (var 0) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      zle ((weighted A one).val (var 0) (pairT (var 1) (Syn.shift (Syn.shift x))))
        ((weighted B one).val (var 0) (pairT (var 1) (Syn.shift (Syn.shift x))))))

ipra_subst rowBoundAt [Syn.subst_shift,Syn.shift_subst,subst_prime,subst_zle,
  ZB.subst_val,subst_pairT]

theorem indexed_row_bound (h : Γ ⊢[PRAAx] rowBound A B m N) :
    indexed Γ m ⊢[PRAAx] primeMajorant (row A one) (row B one) (atIndex N) := by
  change Γ ⊢[PRAAx] rowBoundAt A B m N (var 0) at h
  have a := at_index m h
  rw [subst_rowBoundAt,Syn.subst_var] at a
  have hi := index_lt (Γ := Γ) m
  unfold primeMajorant
  ipra_enter [hp,prime] with [hi] using [subst_fstT]
  rw [row_at,row_at]
  have e := (a.allOpen.wk.wk.impE hp).impE prime
  have b := e.allE (fstT (var 1))
  simp [ZB.subst_val,subst_pairT] at b
  rw [show Syn.shift (sndT (var 0 : PTm 1)) = sndT (var 1) by
    simp only [Syn.shift,subst_sndT,Syn.subst_var]; rfl] at b
  exact b.impE hi

theorem balance_of_row_bound {s : Scale} {C : ZB} {v M L : PTm 1} {a H : ZT 1}
    (hw : s.w = column M L) (hn : s.N = atIndex N)
    (h : Γ ⊢[PRAAx] rowBound A B m N)
    (test : indexed Γ m ⊢[PRAAx] balancedBudget s a (row B one) C v H) :
    indexed Γ m ⊢[PRAAx] balancedBudget s a (row A one) C v H := by
  have e : indexed Γ m ⊢[PRAAx] zle (total s (row A one)) (total s (row B one)) := by
    unfold total
    rw [hw,hn]
    exact weighted_column_le _ _ _ _ _ (indexed_row_bound h)
  unfold balancedBudget at test ⊢
  ipra_zle zsl test + 𝔞 (s.K*s.U)*zsl e

#print axioms indexed_row_bound
#print axioms balance_of_row_bound

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
