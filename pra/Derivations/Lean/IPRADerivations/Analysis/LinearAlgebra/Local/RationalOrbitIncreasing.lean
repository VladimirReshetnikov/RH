import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCount
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Monotonicity of the orbit count

Evaluate both cutoffs in the box for the larger cutoff. Each word
accepted at the smaller cutoff remains accepted there. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory of_derivation)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open RationalColumnSearch (count read_integer)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)

theorem orbitBit_mono {n : ℕ} {Γ : List (Fm PTm n)} {E d X s t : PTm n} (e D C : PTm n)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hd : Γ ⊢[PRAAx] le one d) (st : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (orbitBit E e d D C s X) (orbitBit E e d D C t X) := by
  ipra_rcases orbitBit_cases E e d D C s X as off | on with [base,ix,hd,st]
  · exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
  ipra_rcases orbitBit_spec base ix hd on as ⟨sel,cap,live⟩
  have hit := orbitBit_of_selected sel (le_trans cap st) live
  exact le_congr on.eqSymm hit.eqSymm (le_refl one)

variable {M : PRAModel} {x : M.V} {E d s t : PTm 1}

theorem wordCount_mono (e D C H : PTm 1)
    (basis : integerBasis E d ∈ theory M x) (hd : le one d ∈ theory M x)
    (st : le s t ∈ theory M x) :
    le (wordCount E e d D C s H) (wordCount E e d D C t H) ∈ theory M x := by
  have all := bounded M x
    (le (inst2 (wordGrid E e d D C s H) (var 0) (Syn.shift (var 0 : PTm 1)))
      (inst2 (wordGrid E e d D C t H) (var 0) (Syn.shift (var 0 : PTm 1)))) trivial (count d H) (by
        intro k _
        simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,wordGrid_at]
        ipra_derive [basis,hd,st]
        exact orbitBit_mono e D C basis (read_integer d H k) hd st)
  ipra_derive [all]
  exact sum_le_params _ _ _ _ _ all

theorem orbit_increasing {e : PTm 1} (D C : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x) :
    LatticeCount.increasing M x (orbitCount E e d D C) := by
  intro s t st
  have fit := ipra_fact [st,hd] => le_trans st (cutoff_self t hd)
  have eq := orbit_count_at D alg basis ie hd fit (of_derivation .nil (le_refl (C * succ t)))
  ipra_derive [eq,bound := wordCount_mono e D C (C * succ t) basis hd st]
  exact le_congr eq.eqSymm (.eqRefl _) bound

#print axioms orbitBit_mono
#print axioms wordCount_mono
#print axioms orbit_increasing

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
