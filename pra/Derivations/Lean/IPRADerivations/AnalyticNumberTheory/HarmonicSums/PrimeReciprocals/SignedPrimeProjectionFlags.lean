import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagOperator
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerMixedBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionAllowance

/-! # Clear a projected image by selecting rows along a common flag

The determinant cost may be supplied as a signed sum or by bounding
each diagonal valuation. Only the chosen eigenvalue of each operator
is charged. The full family must clear the same projected input. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr)
open PrimePowerDyadic (cap fits total_le_cap)
open Primes (prime)
open RationalLocalClearing (projectedTarget)
open RationalLocalFlag
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalProductValues (bounded)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant (nonzeroDiagonal diagCellBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Projection n} {p limit A B L k u c d R : PTm n}

structure FlagData (n : ℕ) where
  E : PTm n
  G : PTm n
  T : PTm n
  S : PTm n
  W : PTm n

def flagSource (P : Projection n) (p : PTm n) (D : FlagData n) :=
  nonzero (determinant D.E P.k) ⋏
    (eigenRows D.G D.E D.S P.k ⋎ flagActs D.G D.E D.T D.S P.k) ⋏
    nonzeroDiagonal D.S P.k ⋏
    commonImage p D.G (projectedTarget p P.H P.V P.F P.b P.k P.d) P.k P.d ⋏
    (integralOperators p D.G P.k ⋎ matEq (matMul P.F D.W P.b P.d P.k) P.V P.b P.k)

def flagOperator (P : Projection n) (p : PTm n) (D : FlagData n) :=
  assemble p D.E D.G P.k

variable {D : FlagData n}

theorem clears_of_flag (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] P.flagSource p D)
    (price : Γ ⊢[PRAAx] zle (RationalProductValues.total diagCellBody p P.k D.S) (ZT.ofNat limit)) :
    Γ ⊢[PRAAx] P.clearsAt p limit (P.flagOperator p D) D.W := by
  unfold flagSource at src
  ipra_rcases src as ⟨nz,h,reg,img,choice⟩
  have det := assemble_value hp nz h reg
  refine .andI det.andE₁ (.andI (assemble_clears D.E hp img)
    (.andI (zle_congr (ZT.toZ_eq det.andE₂).symm rfl price) ?_))
  ipra_cases choice as [int,incl] with [hp]
  · exact .orI₁ (assemble_integral D.E hp int)
  · exact .orI₂ incl

theorem clears_of_diagonal (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] P.flagSource p D)
    (cost : Γ ⊢[PRAAx] bounded diagCellBody p P.k D.S d R)
    (fits : Γ ⊢[PRAAx] fits p A B L k u c P.k d R) :
    Γ ⊢[PRAAx] P.clearsAt p (cap p A B L k u c) (P.flagOperator p D) D.W :=
  clears_of_flag hp src (total_le_cap cost fits)

variable {Δ : List (Fm PTm 1)} {Q : Projection 2}
  {N a b l r v z : PTm 1} {F : FlagData 2} {e y : PTm 2}

def flagEntry (Q : Projection 2) (F : FlagData 2) :=
  (Q.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))).flagOperator (var 0) F

def cappedFlags (Q : Projection 2) (N a b l r v z : PTm 1) (F : FlagData 2) (e y : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let P := Q.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
    P.setup (var 0) ⋏ P.flagSource (var 0) F ⋏ bounded diagCellBody (var 0) P.k F.S e y ⋏
    fits (var 0) (Syn.shift a) (Syn.shift b) (Syn.shift l)
      (Syn.shift r) (Syn.shift v) (Syn.shift z) P.k e y)

theorem capped_of_flags (h : Δ ⊢[PRAAx] Q.cappedFlags N a b l r v z F e y) :
    Δ ⊢[PRAAx] Q.cappedOperators N a b l r v z (Q.flagEntry F) F.W := by
  refine .allI (.impI (.impI ?_))
  have t := (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact .andI t.andE₁ (clears_of_diagonal Prf.hyp0 t.andE₂.andE₁
    t.andE₂.andE₂.andE₁ t.andE₂.andE₂.andE₂)

#print axioms clears_of_flag
#print axioms clears_of_diagonal
#print axioms capped_of_flags

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
