import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCutoff
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionVariation

/-! # Variation of the selection test with a positive norm cutoff

Selection is intersected with the norm sublevel set and the complement
of the zero sublevel set. Each additional test costs at most 2d changes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalAffineDeterminant (column normCutoff normCutoff_at norm_variation)
open RowVariation (boundedIndicator)
open LeanProofs.IPRA.SumTactics (inst2_one inst2_mul inst2_monus)

def orbitCost {n : ℕ} (d D C : PTm n) := selectionCost d D C + ((d+d)+(d+d))

def orbitOn (E e d D C t P Q : PTm 1) : PTm 2 :=
  selectionOn E e d D C (affineColumn P Q d) *
    (normCutoff E P Q d t * monus one (normCutoff E P Q d zero))

theorem orbitOn_at (E e d D C t P Q i : PTm 1) :
    inst2 (orbitOn E e d D C t P Q) i (var 0) = orbitBit E e d D C t (column P Q d i) := by
  simp only [orbitOn,inst2_mul,inst2_monus,inst2_one,selectionOn_at,affineColumn_at,normCutoff_at]
  rfl

theorem orbit_variation_at {M : PRAModel} {x : M.V} {E e d P Q : PTm 1} (D C t N : PTm 1)
    (base : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x)
    (hp : integerRect P d one ∈ theory M x) (hq : integerRect Q d one ∈ theory M x)
    (hd : le one d ∈ theory M x) :
    boundedIndicator M x (orbitOn E e d D C t P Q) N (orbitCost d D C) :=
  ((affine_integral N hp hq).selection base ie hd D C).mul
    ((norm_variation t N base hp hq).mul (norm_variation zero N base hp hq).complement)

#print axioms orbitOn_at
#print axioms orbit_variation_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
