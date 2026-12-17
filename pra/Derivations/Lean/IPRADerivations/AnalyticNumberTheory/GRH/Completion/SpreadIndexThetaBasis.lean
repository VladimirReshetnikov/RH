import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupportFirst
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaInputs

/-! # Both theta tables from a single stored basis

Use the same support addresses in the original and conjugate packets.
The local measurement controls both changed matrices. Before changing
the basis, only its first column enters the volume estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalConstantMatrix (segment)
open RationalDivision (divide)
open RationalLocalClearing (Readout)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul integralRect)
open RationalWeightedLocal (weightLe)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (basisPackets subst_basisPackets basis_supports basis_auxiliary basis_first
  templates)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def TerminalTraceGram.Data.withBasis (a : Data n) (r o : PTm n) : Data n :=
  { a with
    original := basisPackets a.original a.classes a.columns a.support r o
    conjugate := basisPackets a.conjugate a.classes a.columns a.support r o }

namespace TerminalIndexStack.ThetaCosts

variable (u : ThetaCosts n) (a : Data 1) (cut r o : PTm 1)
variable {U : PTm 2} {t : Readout n} {p q x B b R L order y : PTm n}

def basisPrices (p q x B b : PTm n) :=
  let X := scalarAt a.support x
  let M := scalarAt cut x
  let m := scalarAt a.degree x
  let side := fun (v : ThetaWeights n) (P : PTm 1) =>
    templates p v.response v.group M m (scalarAt P x) (scalarAt a.classes x)
      (scalarAt a.coordinates x) (scalarAt a.group x) X ⋏
    weightLe p (multiply v.filling (v.projectedWeight b)) q
  integralRect p (scaleMat u.right.support B X one) X one ⋏
  weightLe p u.right.selected (divide q u.volume) ⋏
  side u.left a.conjugate ⋏ side u.right a.original

def basisTests (p q x B b : PTm n) :=
  stores (scalarAt cut x) (scalarAt o x)
    (segment B (scalarAt a.support x) (scalarAt r x) (pred (scalarAt a.degree x))) ⋏
  u.basisPrices a cut p q x B b

theorem common_withBasis (src : Γ ⊢[PRAAx] u.common a cut r p x) :
    Γ ⊢[PRAAx] u.common (a.withBasis r o) cut r p x := by
  refine .andI (.andI src.andE₁.andE₁ ?_) (.andI (.andI src.andE₂.andE₁.andE₁ ?_) src.andE₂.andE₂)
  · simpa only [Data.withBasis,scalarAt,subst_basisPackets] using
      basis_auxiliary (scalarAt a.support x) (scalarAt o x) src.andE₁.andE₂
  · simpa only [Data.withBasis,scalarAt,subst_basisPackets] using
      basis_auxiliary (scalarAt a.support x) (scalarAt o x) src.andE₂.andE₁.andE₂

theorem supports_of_basis (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (target : Γ ⊢[PRAAx] t.checks U p R L (scalarAt a.support x) order y)
    (inv : Γ ⊢[PRAAx] t.inverseBound p b (scalarAt a.support x))
    (src : Γ ⊢[PRAAx] u.basisTests a cut r o p q x B b) :
    Γ ⊢[PRAAx] u.supports (a.withBasis r o) cut r p q
      (matMul R B L (scalarAt a.support x) (scalarAt r x)) L x b b := by
  dsimp only [basisTests,basisPrices] at src
  ipra_rcases src as ⟨stored,first,ratio,⟨left,lprice⟩,right,rprice⟩
  refine .andI ?_ (.andI ratio (.andI (.andI lprice ?_) (.andI rprice ?_)))
  · simpa only [ThetaWeights.prefixBounds,Data.withBasis,scalarAt,subst_basisPackets] using
      basis_first hp hm hk hr right stored first
  · simpa only [Data.withBasis,scalarAt,subst_basisPackets] using
      basis_supports hp hm hk hr left stored target inv
  · simpa only [Data.withBasis,scalarAt,subst_basisPackets] using
      basis_supports hp hm hk hr right stored target inv

theorem measured_of_basis (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (target : Γ ⊢[PRAAx] t.checks U p R L (scalarAt a.support x) order y)
    (inv : Γ ⊢[PRAAx] t.inverseBound p b (scalarAt a.support x))
    (base : Γ ⊢[PRAAx] u.common a cut r p x)
    (src : Γ ⊢[PRAAx] u.basisTests a cut r o p q x B b) :
    Γ ⊢[PRAAx] u.measured (a.withBasis r o) cut r p q
      (matMul R B L (scalarAt a.support x) (scalarAt r x)) L x :=
  u.measured_of_supports (a.withBasis r o) cut r hp hm hh hk hr
    (u.common_withBasis a cut r o base)
    (u.supports_of_basis a cut r o hp hm hk hr target inv src)

#print axioms common_withBasis
#print axioms supports_of_basis
#print axioms measured_of_basis

end TerminalIndexStack.ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
