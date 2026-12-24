import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitLarger

/-! # Scaling the orbit count

For t ≤ R^d the small side 2CR+1 suffices. Comparing it to its
q-fold dilation incurs one boundary term of degree d−1 in R.
Both counts in the conclusion are independent of the boxes used. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel pra_of_models)
open RationalAffineDeterminant (retained_basis retained_rect)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open CloseExtrema (close)
open RationalColumnSearch (radix)

variable {M : PRAModel} {x : M.V} {E e d C t H R q : PTm 1}

def orbitScaleBound (E e d D C t R q : PTm 1) :=
  close (pw q d * (d * (pw (radix (C*R)) (pred d) * orbitCost d D C)))
    (orbitCount E e d D C (pw q d*t)) (pw q d * orbitCount E e d D C t)

theorem orbit_scale_at (D : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x)
    (hq : le one q ∈ theory M x) (ht : le t (pw R d) ∈ theory M x) :
    orbitScaleBound E e d D C t R q ∈ theory M x := by
  have small := orbit_count_at D alg basis ie hd ht (of_derivation .nil (le_refl (C*R)))
  have large := larger_count_at D alg basis ie hd hq (ipra_fact [ht] => cutoff_scaled q ht)
    (of_derivation .nil (scaled_radius C R q))
  have bound := orbit_dilation_at D C t alg basis ie (center_integer d (C*R)) hd
    (of_derivation .nil (Common.one_le_succ (two*(C*R)))) hq
  ipra_derive [small,large,bound]
  have rhs := (congrMul (.eqRefl (pw q d)) small).eqSymm
  exact .andI (le_congr large.eqSymm (congrAdd rhs (.eqRefl _)) bound.andE₁)
    (le_congr rhs (congrAdd large.eqSymm (.eqRefl _)) bound.andE₂)

theorem orbit_scale (E e d D C t R q : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Fm.all (isRatAlg E e d ⟶ integerBasis E d ⟶
      integerRect e d one ⟶ le one d ⟶ le one q ⟶ le t (pw R d) ⟶
      orbitScaleBound E e d D C t R q) := by
  refine pra_of_models (.all (.imp (retained_alg _ _ _) (.imp (retained_basis _ _)
    (.imp (retained_rect _ _ _) (.qf ⟨trivial,trivial,trivial,trivial,trivial⟩))))) fun M x => ?_
  have hx : Fin.cases x Fin.elim0 = ![x] := by funext i; fin_cases i; rfl
  rw [hx]
  exact orbit_scale_at (M := M) (x := x) (E := E) (e := e) (d := d) (C := C)
    (t := t) (R := R) (q := q) D

#print axioms orbit_scale_at
#print axioms orbit_scale

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
