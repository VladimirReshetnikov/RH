import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalIndex

/-! # Selecting a generator in a given integral lattice

The local hypothesis AR = L(X) certifies that every multiple of X
belongs to A. In particular the chosen associate remains in A and
has exactly the same size relative to A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalCosetCode (latticeMem latticeMem_image)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnSearch (read read_integer count)
open RationalGaugeMinimum (balanceBound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X A R v H S : PTm n}

theorem relative_index_spec (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d)
    (h : Γ ⊢[PRAAx] le (relativeSize E A d X) v)
    (fit : Γ ⊢[PRAAx] le (weight A d * v) (pw S d))
    (wide : Γ ⊢[PRAAx] le (balanceBound d D e * S) H) :
    let j := orbitIndex E e d D H X
    let Y := read d H j
    Γ ⊢[PRAAx] lt j (count d H) ⋏
      (orbitWord E e d D (balanceBound d D e) (weight A d * v) H j ≐ one) ⋏
      latticeMem A d Y ⋏ samePrincipal E d X Y ⋏ (relativeSize E A d Y ≐ relativeSize E A d X) := by
  have bound := (relative_cutoff v base ia nz ix ir factor).iffMp h
  ipra_rcases orbit_index_spec field base ie cap hd ix live bound fit wide as ⟨inside,on,inv,eq⟩
  have iy := read_integer (Γ := Γ) d H (orbitIndex E e d D H X)
  have mem := latticeMem_image ia nz hd ir factor inv.andE₁ iy eq
  have alg := field.andE₁.andE₁
  have same := samePrincipal_of_unit alg ie base ix (norm_nonzero field live) iy hd inv eq
  have nEq := (norm_congr E eq).eqSymm.eqTrans (norm_associate alg base ie ix inv)
  exact .andI inside (.andI on (.andI mem (.andI same (congrAp2 quoF nEq (.eqRefl _)))))

#print axioms relative_index_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
