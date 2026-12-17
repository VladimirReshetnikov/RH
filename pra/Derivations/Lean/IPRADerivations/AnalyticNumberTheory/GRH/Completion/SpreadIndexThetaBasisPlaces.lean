import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaPlaces

/-! # Append the selected basis once before testing the primes

The old list length gives the address of the first support entry.
The choice at each exceptional prime is between direct bounds and
the two template estimates with a common inverse frame weight. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append length stores_right subst_append subst_length)
open Primes (prime)
open RationalConstantMatrix (segment subst_segment)
open RationalLocalClearing (Readout)
open RationalMatrixAlgebra (matMul subst_matMul)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalTraceGram (Data)

def TerminalTraceGram.Data.basisCut (a : Data 1) (cut r B : PTm 1) :=
  append cut (segment B a.support r (pred a.degree))

namespace TerminalIndexStack.ThetaCosts

variable {n : ℕ} {Γ : List (Fm PTm n)} (u : ThetaCosts n) (a : Data 1) (cut r B : PTm 1)
variable {t : Readout n} {U : PTm 2} {p q x R L N y b : PTm n}

theorem appended_tests
    (src : Γ ⊢[PRAAx] u.basisPrices a (a.basisCut cut r B) p q x (scalarAt B x) b) :
    Γ ⊢[PRAAx] u.basisTests a (a.basisCut cut r B) r (length cut) p q x (scalarAt B x) b := by
  refine .andI ?_ src
  simp only [Data.basisCut,scalarAt,subst_append,subst_segment,subst_length,PTm.subst_pred]
  exact stores_right _ _

def basisChoice (t : Readout n) (p q x b : PTm n) :=
  let L := a.basisCut cut r B
  u.common a L r p x ⋏
    (u.direct (a.withBasis r (length cut)) L r p q x ⋎
      (t.inverseBound p b (scalarAt a.support x) ⋏
        u.basisPrices a L p q x (scalarAt B x) b))

theorem choice_of_basis (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (target : Γ ⊢[PRAAx] t.checks U p R L (scalarAt a.support x) N y)
    (src : Γ ⊢[PRAAx] u.basisChoice a cut r B t p q x b) :
    let M := a.basisCut cut r B
    let A := a.withBasis r (length cut)
    let W := matMul R (scalarAt B x) L (scalarAt a.support x) (scalarAt r x)
    Γ ⊢[PRAAx] u.common A M r p x ⋏
      (u.direct A M r p q x ⋎ u.measured A M r p q W L x) := by
  intro M A W
  have base := src.andE₁
  have branch := src.andE₂
  refine .andI (u.common_withBasis a M r (length cut) base) ?_
  ipra_cases branch as [direct,graph] with [hp,hm,hh,hk,hr,target,base]
  · exact .orI₁ direct
  · exact .orI₂ (u.measured_of_basis a M r (length cut) hp hm hh hk hr target graph.andE₁
      base (u.appended_tests a cut r B graph.andE₂))

private theorem at_one (F : PTm 1) : scalarAt F (var 1 : PTm 2) = Syn.shift F :=
  TerminalWeightedWitness.read F

theorem choice_at_prime {Γ : List (Fm PTm 2)} (u : ThetaCosts 2) (R L : PTm 1)
    {t : Readout 2} {N y q b : PTm 2}
    (hp : Γ ⊢[PRAAx] prime (var 0))
    (hm : Γ ⊢[PRAAx] le one (Syn.shift a.degree)) (hh : Γ ⊢[PRAAx] le one (Syn.shift a.rows))
    (hk : Γ ⊢[PRAAx] le one (Syn.shift r))
    (hr : Γ ⊢[PRAAx] le (Syn.shift r) (Syn.shift a.columns))
    (target : Γ ⊢[PRAAx] t.checks U (var 0) (Syn.shift R) (Syn.shift L) (Syn.shift a.support) N y)
    (src : Γ ⊢[PRAAx] u.basisChoice a cut r B t (var 0) q (var 1) b) :
    let M := a.basisCut cut r B
    let A := a.withBasis r (length cut)
    let W := matMul R B L a.support r
    Γ ⊢[PRAAx] u.common A M r (var 0) (var 1) ⋏
      (u.direct A M r (var 0) q (var 1) ⋎
       u.measured A M r (var 0) q (Syn.shift W) (Syn.shift L) (var 1)) := by
  intro M A W
  have e : Syn.shift W = matMul (Syn.shift R) (Syn.shift B) (Syn.shift L)
      (Syn.shift a.support) (Syn.shift r) := by
    simp only [W,Syn.shift,subst_matMul]
  rw [e]
  have h := u.choice_of_basis a cut r B (x := var 1) (U := U) (R := Syn.shift R)
    (L := Syn.shift L) (N := N) (y := y) hp (by rw [at_one]; exact hm)
    (by rw [at_one]; exact hh) (by rw [at_one]; exact hk) (by rw [at_one,at_one]; exact hr)
    (by rw [at_one]; exact target) src
  dsimp only at h
  rw [at_one B,at_one a.support,at_one r] at h
  exact h

#print axioms choice_at_prime

end TerminalIndexStack.ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
