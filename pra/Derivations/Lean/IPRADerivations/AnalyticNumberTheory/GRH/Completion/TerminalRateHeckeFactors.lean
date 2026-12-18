import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeLift
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

/-! # The common height bound for all lift indices

The comparison and five inverse families depend on the current lift.
The rank, direction identity and budget hold in the original context.
Keep the unused part of the inverse price until all lifts have been
combined, to allow one transfer for the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open SignedPrimeHeight (Scale atIndex atIndexZ at_index bound indexed combine product
  of_primes row realAt index_column factors factors_of_indexed)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainWeight (column)
open TerminalDeterminantProduct (primeMajorant)

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L : PTm 1}

/-- The comparison cost and the inverse cost can use the same one-parameter
code containing the lift index and the original parameter. -/
structure Parts where
  comparison : ZT 1
  charges : ZB
  inverse : InverseRows

def Parts.tests (p : Parts) (s : Scale) (a R : ZB) (T f m b N r β n J P v : PTm 1) :=
  let j := atIndex n
  let l := atIndex m
  let d := atIndex v
  bound s.index p.comparison p.charges (ZT.ofNat (d*(num 3*
    arch (atIndex T) (atIndex f) l (atIndex b)+atIndex r*atIndex β))) ⋏
  p.inverse.tests s.index j l (atIndex N) (atIndex T) (atIndex β) (atIndex J) (atIndex P) ⋏
  zle (realAt a) (p.comparison+ZT.ofNat d*p.inverse.arch j l) ⋏
  primeMajorant (row R one) (combine p.charges (p.inverse.fees j l) d) s.index.N

theorem all_lifts (hw : s.w = column M L) (p : Parts) (a R : ZB)
    (T f m b N r k β n J P Δ v η : PTm 1)
    (even : Γ ⊢[PRAAx] k ≐ two*n)
    (gap : Γ ⊢[PRAAx] P+Δ ≐ J)
    (room : Γ ⊢[PRAAx] le (η+two*k*N*T) (two*k*β))
    (test : indexed Γ m ⊢[PRAAx] p.tests s a R T f m b N r β n J P v) :
    Γ ⊢[PRAAx] factors s m a R one (ZT.ofNat v*(lift T f m b N r k β Δ-ZT.ofNat η)) := by
  apply factors_of_indexed
  dsimp only [Parts.tests] at test
  ipra_rcases test as ⟨cmp,rows,real,finite⟩
  have col : s.index.w = column (atIndex M) (atIndex L) := by
    change sndB s.w = _
    rw [hw,index_column]
  have e : indexed Γ m ⊢[PRAAx] atIndex k ≐ two*atIndex n := by
    simpa only [atIndex,scalarAt,Fm.subst_eq,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
      using at_index m even
  have g : indexed Γ m ⊢[PRAAx] atIndex P+atIndex Δ ≐ atIndex J := by
    simpa only [atIndex,scalarAt,Fm.subst_eq,PTm.subst_add] using at_index m gap
  have spare : indexed Γ m ⊢[PRAAx] le
      (atIndex η+two*atIndex k*atIndex N*atIndex T) (two*atIndex k*atIndex β) := by
    simpa only [atIndex,scalarAt,subst_le,PTm.subst_mul,PTm.subst_add,two,one,
      PTm.subst_succ,PTm.subst_zero] using at_index m room
  have inv := inverse_of_rows col p.inverse _ _ _ _ _ _ _ _ _ _ e g spare rows
    (zle_refl _) (R := p.inverse.fees (atIndex n) (atIndex m))
    (by unfold primeMajorant; ipra_enter [_hi,_hp]; exact zle_refl _)
  apply of_primes col (product (atIndex v) cmp inv) real finite
  simp only [atIndexZ,lift,inversePrice,ZT.subst_mul,ZT.subst_ofNat,ZT.subst_add,ZT.subst_sub,
    PTm.subst_mul,PTm.subst_add,PTm.subst_num,subst_arch,atIndex,scalarAt]
  ipra_zle 0

#print axioms all_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
