import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorActionLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorBaseActions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompressedRadical
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorSplitImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitEntryRetraction

/-! # Retaining the reduced algebra when adjoining further factors

The projection for a ramified factor splits the image of multiplication
by S modulo p. We keep the smaller trace order and the lifts of its
basis actions so that another good factor can be adjoined on the left.
Only at the end do we apply the radical test. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalStarAlgebraTraceForm (blockMetric inRegAlg subst_inRegAlg stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {p S T L d i : PTm n}

structure SliceData (Γ : List (Fm PTm n)) (A B : TraceOrder n) (p S T P J D d : PTm n) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  base : Γ ⊢[PRAAx] B.valid
  good : Γ ⊢[PRAAx] B.goodAt p
  rs : Γ ⊢[PRAAx] inRegAlg A.E A.a A.dim S
  rt : Γ ⊢[PRAAx] inRegAlg A.E A.a A.dim T
  multiple : Γ ⊢[PRAAx] primeMultiple p S T A.dim
  nil : Γ ⊢[PRAAx] nilpotentAt p T A.dim d
  split : Γ ⊢[PRAAx] splitImage p S P J D A.dim B.dim
  lifts : Γ ⊢[PRAAx] liftsBasis A.E A.a B.E P J A.dim B.dim

def HasSlice (Γ : List (Fm PTm n)) (A : TraceOrder n) (p : PTm n) : Prop :=
  ∃ B S T P J D d, SliceData Γ A B p S T P J D d

theorem HasSlice.radical_at_rank {h : PTm n} (r : HasSlice Γ A p) (hp : Γ ⊢[PRAAx] prime p)
    (dim : Γ ⊢[PRAAx] A.dim ≐ h) :
    ∃ T k : PTm n, Γ ⊢[PRAAx] radicalAt p A.E A.a T h ⋏ inRegAlg A.E A.a h T ⋏
      nilpotentAt p T h k := by
  obtain ⟨_,_,T,_,_,_,k,f⟩ := r
  refine ⟨T,k,?_⟩
  ipra_rw [← dim] using [subst_radicalAt,subst_inRegAlg,subst_nilpotentAt]
  exact .andI (compressed_radical hp f.valid.andE₂.andE₁.andE₁ f.base.andE₂.andE₁.andE₁
    f.rs f.rt f.multiple f.split f.lifts (reduced hp f.base f.good)) (.andI f.rt f.nil)

theorem HasSlice.adjoin (r : HasSlice Γ A p) (hp : Γ ⊢[PRAAx] prime p)
    (v : Γ ⊢[PRAAx] B.valid) (good : Γ ⊢[PRAAx] B.goodAt p) : HasSlice Γ (B.tensor A) p := by
  obtain ⟨C,S,T,P,J,D,k,h⟩ := r
  have s := v.andE₂.andE₁.andE₁
  have t := h.valid.andE₂.andE₁.andE₁
  have pos := Common.one_le_mul B.dim A.dim v.andE₁ h.valid.andE₁
  let I := identityMat B.dim
  exact ⟨B.tensor C,blockMetric S B.dim A.dim,blockMetric T B.dim A.dim,
    matKron I P B.dim B.dim C.dim A.dim,matKron I J B.dim B.dim A.dim C.dim,
    matKron I D B.dim B.dim C.dim A.dim,k,
    tensor_valid v h.valid,tensor_valid v h.base,tensor_good hp good h.good,
    block_regular s t pos h.rs,block_regular s t pos h.rt,block_prime _ h.multiple,
    block_nilpotent _ hp h.nil,split_tensor hp (split_identity B.dim hp) h.split,
    tensor_lifts_basis s.andE₁ t.andE₁ pos h.lifts⟩

theorem split_of_factor (hp : Γ ⊢[PRAAx] prime p)
    (unit : A.a = stdCol A.dim zero) (fac : Γ ⊢[PRAAx] A.ramifiedFactor p S T L d i zero) :
    ∃ D, Γ ⊢[PRAAx] splitImage p S L A.a D A.dim one := by
  unfold ramifiedFactor at fac
  have row := fac.andE₂.andE₂.andE₂.andE₂.andE₂
  obtain ⟨D,ret⟩ := entry_retraction hp row.andE₁ row.andE₂.andE₁ row.andE₂.andE₂.andE₁
  rw [← unit] at ret
  refine ⟨D,?_⟩
  ipra_rcases fac as ⟨_,_,_,_,is,_,hj,_,il,low⟩
  refine .andI is (.andI il (.andI ?_ (.andI ret.andE₁ (.andI ret.andE₂ ?_))))
  · rw [unit]
    refine integralRect_subMat _ _ _ _ _ _ _ _ ?_ ?_ (integralRect_identityMat p A.dim hp)
    · ipra_le!
    · ipra_le! with [hj]
  · exact transAt hp low (eqAt hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

#print axioms HasSlice.radical_at_rank
#print axioms HasSlice.adjoin
#print axioms split_of_factor

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
