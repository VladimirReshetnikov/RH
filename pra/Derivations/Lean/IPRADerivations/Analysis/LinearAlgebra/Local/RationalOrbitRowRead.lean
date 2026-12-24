import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRead
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitRatioCongruence

/-! # Reading a ratio of first rows from a word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory boxData boxSeed leftDigits rightDigits digitBox
  boxSeed_read leftDigits_read rightDigits_read)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {w b : PTm 1} {H : PTm 2}

/-- Compute the first-row ratio directly from the word, with fixed bodies. -/
def wordRatio (p : OrderProgram) (V : PTm 2) (q b w : PTm 1) :=
  let F (D : PTm 3) := monomial (boxSeed V) D p.E p.e p.d q zero (boxData q b w (var 0))
  unitRatio p (F rightDigits) (F leftDigits)

theorem SeedUnits.word_ratio (u : SeedUnits M x p V q)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (b w : PTm 1) :
    UnitColumn M x p (wordRatio p V q b w) ∧
    matEq (wordRatio p V q b w)
      (rowRatio p V (digitBox q b (fstT w)) (digitBox q b (sndT w)) q) p.d one ∈ theory M x := by
  have seeds (j : PTm 1) (hj : lt j q ∈ theory M x) :=
    UnitColumn.of_code (u j hj) (boxSeed_read V q b w j)
  have code (j : PTm 1) (_ : lt j q ∈ theory M x) := boxSeed_read (M := M) (x := x) V q b w j
  have a := monomial_unit ord rightDigits zero seeds
  have c := monomial_unit ord leftDigits zero seeds
  exact ⟨(a.ratio c ord).1,
    a.ratio_congr c (monomial_unit ord _ zero u) (monomial_unit ord _ zero u) ord
      (monomial_congr₂ p.E p.e p.d code (fun j _ => rightDigits_read q b w zero j))
      (monomial_congr₂ p.E p.e p.d code (fun j _ => leftDigits_read q b w zero j))⟩

#print axioms SeedUnits.word_ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
