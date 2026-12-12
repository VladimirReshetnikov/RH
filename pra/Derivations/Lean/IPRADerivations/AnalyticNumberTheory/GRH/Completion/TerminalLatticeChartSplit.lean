import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartScaled

/-! The split chart at a finite place. It suffices to test the
scaled values on column zero and express the signed polynomial
errors in the sampled basis with integral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalSyntheticDivision (qadd_congr)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalMatrixProductDeterminant (product)
open TerminalIndexedCompanion (unit integral_unit)
open TerminalIndexedLattice (walk)
open TerminalIndexedMatrix (mul lift subst_mul subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorRow (F H c T E m i : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  defect (Syn.shift F) (Syn.shift H) (Syn.shift c) (Syn.shift T) (Syn.shift m) (Syn.shift i) (var 0) ≐
    cell (mul (lift (Syn.shift E) (Syn.shift m))
      (lift (vandermonde (Syn.shift T) (Syn.shift m)) (Syn.shift m)) (Syn.shift m)) (Syn.shift i) (var 0))

def errors (F H c T E m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  errorRow (Syn.shift F) (Syn.shift H) (Syn.shift c) (Syn.shift T) (Syn.shift E) (Syn.shift m) (var 0))

ipra_subst errorRow [subst_defect,subst_cell,subst_mul,subst_lift,subst_vandermonde,Syn.subst_shift,Syn.shift_subst]
ipra_subst errors [subst_errorRow,Syn.subst_shift,Syn.shift_subst]

theorem error_at {F H c T E m i j : PTm n} (h : Γ ⊢[PRAAx] errors F H c T E m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] defect F H c T m i j ≐ cell (mul (lift E m) (lift (vandermonde T m) m) m) i j := by
  ipra_specialize h at i as e with [hi] using [errors,subst_errorRow]
  ipra_elim e at j with [hj] using [errorRow,subst_defect,subst_cell,subst_mul,subst_lift,subst_vandermonde]

theorem chart (F H c T E m : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (e : Γ ⊢[PRAAx] errors F H c T E m) :
    Γ ⊢[PRAAx] withError (vandermonde T m) (action F H c m) (diag (image F H c T m) m)
      E (vandermonde T m) m m := by
  unfold withError sumCells sumRow
  ipra_enter [hi,hj] with [h,e] using [subst_input,subst_errors,subst_vandermonde,subst_action,subst_diag,
    subst_image,RationalRowSpanGaussianEmbedding.subst_matrix,GaussianRationalRightMapRank.subst_rightMap]
  ipra_scope [i,j] sh Δ shifting [F,H,c,T,m]
  exact (scaled F' H' c' T' m' i j h hi hj).eqTrans
    (qadd_congr (diag_action _ _ _ _ _ hi hj).eqSymm (error_at e hi hj))

theorem self (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] recovers C (unit m) C m m := by
  have h := (TerminalLatticeMap.identity p C m hp).andE₂
  have e : Γ ⊢[PRAAx] same (mul (lift C m) (lift (unit m) m) m) (lift C m) m m := by
    unfold same TerminalIndexedMatrix.sameRow
    ipra_enter [hi,hj] using [subst_mul,subst_lift,TerminalIndexedCompanion.subst_unit]
    exact TerminalIndexedCompanion.identity _ _ _ _ hi hj
  exact symm (trans h e)

theorem split (p F H c T E m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (z : Γ ⊢[PRAAx] firstIntegral p (image F H c T m) m)
    (he : Γ ⊢[PRAAx] integralMatrix p E m) (e : Γ ⊢[PRAAx] errors F H c T E m) :
    Γ ⊢[PRAAx] integralMatrix p (product (vandermonde T m) (walk (action F H c m) (unit m) m i) m) m :=
  approximate _ _ _ _ _ _ _ _ _ i hp (integral_vandermonde _ _ _ hp ht)
    (diag_integral _ _ _ hp z) (integral_unit _ _ hp) he (chart _ _ _ _ _ _ h e) (self p _ _ hp)

#print axioms chart
#print axioms split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
