import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGain

/-! Each prime uses a signed lower estimate for the valuation of
each scalar. Their sum bounds the valuation of the diagonal determinant
at the same scale, including for a list of length zero. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDiagonalMatrix (diagonal subst_diagonal nonzeroEntries subst_nonzeroEntries)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGain (tests)

export RationalDiagonalBounds (factorValues subst_factorValues subst_valuePrefix sum_factor_values
  valuation_of_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCharges (u a E : ZB) (c : PTm 1) (q m S h N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    (factorValues u (var 0) (Syn.shift q) (Syn.shift m) (Syn.shift S)
       (pairT (var 0) (Syn.shift x)) ⋏
     zle (ZT.ofNat (Syn.shift h)*(ZT.ofNat (scalarAt c (Syn.shift x))*
       a.val (var 0) (Syn.shift x)-E.val (var 0) (Syn.shift x)))
       (u.sum (Syn.shift m) (pairT (var 0) (Syn.shift x)))))

private theorem apply_values (v b a E : ZT n) (c S h : PTm n)
    (est : Γ ⊢[PRAAx] zle b (ZT.ofNat S*v))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat h*(ZT.ofNat c*a-E)) b) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*v)) (ZT.ofNat h*(E-ZT.ofNat c*a)) := by
  ipra_zle zsl est + zsl pay

theorem tests_of_rows (u a E : ZB) (c : PTm 1) (q m S h N x : PTm n)
    (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (localValues : Γ ⊢[PRAAx] rowCharges u a E c q m S h N x) :
    Γ ⊢[PRAAx] tests a E c (determinant (diagonal q m) m) S h N N x := by
  unfold tests
  ipra_enter [hi,hp] with [hs] using [subst_nonzeroEntries,subst_determinant,subst_diagonal]
  have e := (localValues.allOpen.wk2.impE hi).impE hp
  have b := valuation_of_rows _ _ _ _ _ _ hp hs e.andE₁
  exact .andI (.impI (apply_values _ _ _ _ _ _ _ b e.andE₂).wk)
    (.impI (le_lt_absurd _ Prf.hyp0 hi.wk))

#print axioms tests_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
