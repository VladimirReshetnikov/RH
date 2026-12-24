import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetKey
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockSums

/-! # The lattice key gives equal blocks on the residue interval

For a nonsingular integral matrix of positive size d and absolute
determinant c, place all c^d residue words into c blocks of width
c^(d−1). Bounded inversion needs only the range and injection proofs. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open LeanProofs.IPRA.Foundations
open BoundedInverse (boundedRange boundedInto boundedInjective)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open private distinctRow from IPRADerivations.Foundations.BoundedInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d : PTm n}

theorem key_range (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] boundedRange key (pw (weight A d) d) (pairT A d) := by
  unfold boundedRange boundedInto
  ipra_enter [_hr] with [ia,nz,hd] using [subst_integerMatrix,subst_nonzero,subst_determinant,subst_weight]
  exact key_lt _ ia nz hd

theorem key_distinct (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] boundedInjective key (pw (weight A d) d) (pairT A d) := by
  unfold boundedInjective distinctRow
  ipra_enter [hr,hs,eq] with [ia,nz,hd] using [subst_integerMatrix,subst_nonzero,subst_determinant,subst_weight]
  exact key_injective ia nz hd hr hs eq

theorem grouping {M : PRAModel} {x : M.V} {A d : PTm 1}
    (ia : integerMatrix A d ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) :
    EqualBlocks.grouping M x key (pw (weight A d) d) (pairT A d) (weight A d) (width A d) :=
  ⟨ipra_fact [ia,nz,hd] => key_range ia nz hd,
   ipra_fact [ia,nz,hd] => key_distinct ia nz hd,
   ipra_fact [hd] => width_size A hd⟩

#print axioms key_range
#print axioms key_distinct
#print axioms grouping

end LeanProofs.IPRA.Analysis.RationalCosetCode
