import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagAmbient
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionUniform

/-! # Check the local operators on ambient columns

The columns in E are independent ambient vectors spanning the target
of the metric projector. Restrict the operators to saturated local
coordinates without changing the selected diagonal entries. There
is no integrality requirement on the original basis E. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (metricLeft metric_right)
open RationalLiftCompression (full_of_gram)
open RationalLocalClearing (span_coordinates)
open RationalLocalFlag
open RationalLocalLattice (rowBasisCoord rowBasisSpan rowBasisCoord_integral width_le)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalProductValues (bounded)
open RationalTriangularDeterminant (diagCellBody nonzeroDiagonal)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : Projection n} {p X : PTm n} {D : FlagData n}

def ambientColumns (P : Projection n) (p : PTm n) :=
  matMul (metricProjector P.H P.V P.b P.k) (rowBasisSpan p P.F P.b P.d) P.b P.b P.d

def ambientSource (P : Projection n) (p : PTm n) (D : FlagData n) (X : PTm n) :=
  fullColumns D.E P.b P.k ⋏ matEq (matMul P.V X P.b P.k P.k) D.E P.b P.k ⋏
    (ambientEigen D.G D.E D.S P.b P.k ⋎ ambientFlag D.G D.E D.T D.S P.b P.k) ⋏
    nonzeroDiagonal D.S P.k ⋏ ambientImage p D.G (P.ambientColumns p) P.b P.k P.d ⋏
    (ambientImage p D.G (rowBasisSpan p P.V P.b P.k) P.b P.k P.k ⋎
      matEq (matMul P.F D.W P.b P.d P.k) P.V P.b P.k)

def restrictData (P : Projection n) (p : PTm n) (D : FlagData n) : FlagData n :=
  let K := rowBasisSpan p P.V P.b P.k
  let Q := rowBasisCoord p P.V P.b P.k
  {D with E := matMul Q D.E P.k P.b P.k, G := RationalLocalFlag.family K Q D.G P.b P.k}

theorem flag_of_ambient (hp : Γ ⊢[PRAAx] prime p) (setup : Γ ⊢[PRAAx] P.setup p)
    (src : Γ ⊢[PRAAx] P.ambientSource p D X) :
    Γ ⊢[PRAAx] P.flagSource p (P.restrictData p D) := by
  unfold ambientSource at src
  ipra_rcases src as ⟨rank,span,act,reg,img,choice⟩
  have wd := width_le (full_of_gram setup.andE₁)
  have q := rowBasisCoord_integral p P.V P.b P.k hp wd
  have e := span_coordinates hp wd span
  let B := rowBasisSpan p P.F P.b P.d
  let L := metricLeft P.H P.V P.b P.k
  have y := span_coordinates hp wd (matEq_trans
    (matEq_symm (matMul_assoc P.V L B P.b P.k P.b P.d))
    (matMul_congr_left B P.b P.b P.d (metric_right P.H P.V P.b P.k)))
  refine .andI (coordinate_det e rank) (.andI (family_acts e act) (.andI reg
    (.andI (family_clears hp q y img) ?_)))
  ipra_cases choice as [int,incl] with [hp,q]
  · exact .orI₁ (family_integral hp q int)
  · exact .orI₂ incl

variable {Δ : List (Fm PTm 1)} {Q : Projection 2} {F : FlagData 2} {Y : PTm 2}
  {N A B L k u c : PTm 1}

def restrictedFlags (Q : Projection 2) (F : FlagData 2) : FlagData 2 :=
  (Q.atEntry (fstT (var 1)) (pairT (var 0) (sndT (var 1)))).restrictData (var 0) F

def ambientFlags (Q : Projection 2) (N A B L k u c : PTm 1) (F : FlagData 2) (Y : PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    let p := var 0
    let P := Q.atEntry (fstT (var 1)) (pairT p (sndT (var 1)))
    let r := Syn.shift k
    let R := (Syn.shift L*val p (Syn.shift A) + r*val p (Syn.shift B))*pw two p + r*Syn.shift u
    P.setup p ⋏ P.ambientSource p F Y ⋏ le P.k (Syn.shift c) ⋏
      bounded diagCellBody p P.k F.S (r*pw two p) R)

theorem uniform_of_ambient (h : Δ ⊢[PRAAx] Q.ambientFlags N A B L k u c F Y) :
    Δ ⊢[PRAAx] Q.uniformFlags N A B L k u c (Q.restrictedFlags F) := by
  refine .allI (.impI (.impI ?_))
  have t := (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact .andI t.andE₁ (.andI (flag_of_ambient Prf.hyp0 t.andE₁ t.andE₂.andE₁) t.andE₂.andE₂)

#print axioms flag_of_ambient
#print axioms uniform_of_ambient

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
