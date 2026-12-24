import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridLines
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateSweep

/-! # Uniform discrepancy between two residue grids

For a box of side Lq, compare the sums of a test over two
arbitrary offsets modulo q. Each grid has L^d points, but the
bound grows only as L^(d−1) for fixed positive dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open NaturalDistance (absd absd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_congr (F : PTm 2) (L q d y : PTm n) {r s : PTm n} (eq : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] count F L q d r y ≐ count F L q d s y :=
  congrAp2 _ (.eqRefl _) (congrPairT eq (.eqRefl _))

open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {F : PTm 2} {L q d r s K : PTm 1}

theorem regular.compare (reg : regular M x F (L*q) d K)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (hr : lt r (pw q d) ∈ theory M x) (hs : lt s (pw q d) ∈ theory M x) :
    le (absd (count F L q d r (var 0)) (count F L q d s (var 0)))
      (d*(pw L (pred d)*K)) ∈ theory M x := by
  have bound := CoordinateLines.sweep (M := M) (x := x) (F := stage F) (L := L) (d := d)
    (K := K) (y := data L q d r s (var 0))
    (fun _ hi h _ _ hl => reg.comparable r s h hL hq hi hl)
  ipra_derive [bound,hq,hr,hs]
  exact le_congr (absd_congr
    ((stage_count _ _ _ _ _ _ _ _).eqTrans (count_congr _ _ _ _ _ (hybrid_zero q r s)))
    ((stage_count _ _ _ _ _ _ _ _).eqTrans (count_congr _ _ _ _ _ (hybrid_end r hq hr hs))))
    (.eqRefl _) bound

#print axioms count_congr
#print axioms regular.compare

end LeanProofs.IPRA.Analysis.ResidueGrid
