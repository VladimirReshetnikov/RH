import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorDenominatorTest
import IPRADerivations.Core.SearchParameters

/-! # Cutting the local Smith form at a given precision

Bounded search finds the first diagonal entry divisible by p^N,
returning the dimension if no entry qualifies. Smith divisibility
then gives the same bound on every entry of each remaining row. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSmithCut

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalLocalSmith (smithS subst_smithS minNat_self local_smith_diag_div
  local_smith_off_diag_zero nonzero_or_rationalEq_zero)
open RationalMatrixAlgebra (integralRect)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuationOrder (atLeast_mono atLeast_of_rationalEq_zero)
open RationalProjectorDenominatorTest (atLeastFailBit subst_atLeastFailBit
  atLeastFailBit_eq_zero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m N i j : PTm n}

private def test : PTm 4 :=
  atLeastFailBit (var 1) (ZT.ofNat (var 2)) (cell (var 3) (var 0) (var 0))

def cut (p A m N : PTm n) := Search.Finite.mu test m ![p,N,smithS p A m m]

@[simp] theorem subst_cut {l : ℕ} (σ : Fin n → PTm l) (p A m N : PTm n) :
    Syn.subst σ (cut p A m N) =
      cut (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m) (Syn.subst σ N) := by
  simp only [cut,Search.Finite.subst_mu]
  congr 1
  funext i
  fin_cases i <;> simp [subst_smithS]

private theorem test_at (i p N S : PTm n) :
    Search.Finite.applyBody test i ![p,N,S] =
      atLeastFailBit p (ZT.ofNat N) (cell S i i) := by
  simp only [Search.Finite.applyBody,test,subst_atLeastFailBit,ZT.subst_ofNat,
    subst_cell,Syn.subst_var]
  rfl

theorem cut_le (p A m N : PTm n) : Γ ⊢[PRAAx] le (cut p A m N) m :=
  (Search.Finite.search_spec test m zero ![p,N,smithS p A m m]).andE₁

theorem before (hi : Γ ⊢[PRAAx] lt i (cut p A m N)) :
    Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat N) (cell (smithS p A m m) i i)) := by
  have miss := (Search.Finite.search_spec test m i ![p,N,smithS p A m m]).andE₂.andE₂.impE hi
  rw [test_at] at miss
  exact .impI (miss.wk.impE ((atLeastFailBit_eq_zero_iff _ _ _).iffMpr Prf.hyp0))

theorem at_cut (hi : Γ ⊢[PRAAx] lt (cut p A m N) m) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat N) (cell (smithS p A m m) (cut p A m N) (cut p A m N)) := by
  have hit := (Search.Finite.search_spec test m zero ![p,N,smithS p A m m]).andE₂.andE₁.impE hi
  rw [test_at] at hit
  exact (atLeastFailBit_eq_zero_iff _ _ _).iffMp hit

theorem after (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hi : Γ ⊢[PRAAx] lt i m) (lower : Γ ⊢[PRAAx] le (cut p A m N) i) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat N) (cell (smithS p A m m) i i) := by
  let b := cut p A m N
  have hb := lt_of_le_of_lt lower hi
  have hit := at_cut hb
  have div := local_smith_diag_div p A m m b i hp hA
    (lt_congr (.eqRefl b) (minNat_self m).eqSymm hb)
    (lt_congr (.eqRefl i) (minNat_self m).eqSymm hi) lower
  ipra_rcases nonzero_or_rationalEq_zero (cell (smithS p A m m) b b) as nz | hz with [hit,div]
  · exact atLeast_mono (hit.impE nz) div.andE₁
  exact atLeast_of_rationalEq_zero _ _ _ (div.andE₂.impE hz)

theorem tail_entry (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (lower : Γ ⊢[PRAAx] le (cut p A m N) i) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat N) (cell (smithS p A m m) i j) := by
  ipra_rcases eq_or_ne i j as same | diff with [hp,hA,hi,hj,lower]
  · ipra_rw [← same] using [subst_atLeast,subst_cell]
    exact after hp hA hi lower
  exact atLeast_of_rationalEq_zero _ _ _ (local_smith_off_diag_zero p A m m i j hp hA hi hj diff)

#print axioms subst_cut
#print axioms cut_le
#print axioms before
#print axioms at_cut
#print axioms after
#print axioms tail_entry

end LeanProofs.IPRA.Analysis.RationalSmithCut
