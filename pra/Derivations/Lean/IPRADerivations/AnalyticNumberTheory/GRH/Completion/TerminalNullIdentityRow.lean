import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIdentityTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCovered
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullNonzero

/-! The simultaneous coordinate alternative makes an entire row of
the computed basis zero when the test table uses identity columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (scaledCoordinates zeroCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem basis_scaled (p D S A h m B i t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i h) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let Y := cell (basis p D S A h m B) i t
    Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one Y Y := by
  dsimp only
  unfold scaledCoordinates
  ipra_enter [hl] with [hp,hm,hi,ht] using [Fermat.subst_prime]
  ipra_scope l sh Δ shifting [p,D,S,A,h,m,B,i,t]
  have red := basis_reduced_at p' D' S' A' h' m' B' i' t' l hp hm hi ht hl
  exact ((congrAp2 remF (one_mul _) (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le (positive D' S' hp)) red).andE₂).eqSymm

/-- Every coordinate of the row vanishes in the original packed basis. -/
theorem coordinate_zero (p D S Y h N B i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) :
    let P := packet p D S
    let A := formTable P Y h N
    let g := commonBasis p D S A h N B
    (Γ ⊢[PRAAx] coordinateNull P (tensor p D) g A h N i u) →
    (Γ ⊢[PRAAx] zeroLine g h i (width P)) := by
  intro P A g tests
  unfold zeroLine
  dsimp only [P,A,g] at *
  ipra_enter [ht] with [hp,hD,hi,hu,tests] using [Fermat.subst_prime]
  ipra_scope t sh Δ shifting [p,D,S,Y,h,N,B,i,u]
  let P₁ := packet p' D' S'
  let A₁ := formTable P₁ Y' h' N'
  let m := succ h' * N'
  let g₁ := commonBasis p' D' S' A₁ h' N' B'
  have hj := slot_lt h' N' u' (succ t) hu (Order.succ_le_succ ht)
  have hm : Δ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le _) hj
  exact identity_zero p' D' S' g₁ A₁ h' m i' _ t hp hD hi hj ht
    (coordinate_column P₁ Y' h' N' u' t hu ht)
    (coordinate_at P₁ (tensor p' D') g₁ A₁ h' N' i' u' t tests ht)
    (basis_scaled p' D' S' A₁ h' m (flatten h' N' B') i' t hp hm hi ht)

theorem coordinate_impossible (p D S Y h N B i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) :
    let P := packet p D S
    let A := formTable P Y h N
    let g := commonBasis p D S A h N B
    Γ ⊢[PRAAx] neg (coordinateNull P (tensor p D) g A h N i u) := by
  intro P A g
  have hh : Γ ⊢[PRAAx] le one h := lt_of_le_of_lt (zero_le _) hi
  have uni := (common_frame p D S A h N B hp hD hh).andE₁
  exact .impI ((row_nonzero p D S g h i hp hD hi uni).wk.impE
    (coordinate_zero p D S Y h N B i u hp.wk hD.wk hi.wk hu.wk Prf.hyp0))

#print axioms coordinate_zero
#print axioms coordinate_impossible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
