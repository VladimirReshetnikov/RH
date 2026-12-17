import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression

/-! # Entrywise reduction of rectangular rational polynomial tables
The input and output degree bounds are independent. The output needs
only enough space for one representative of each residue class. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.Analysis.RationalScalarRows

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def compressedBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  compress (fstT a) (sndT a) (cell (fstT b) (var 0) (var 1)) (fstT (sndT b)) (sndT (sndT b))

def compressedTable (F m A h k e d : PTm n) :=
  table compressedBody h k (pairT (pairT F m) (pairT A (pairT e d)))

ipra_subst compressedTable

theorem compressed_at (F m A h k e d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (compressedTable F m A h k e d) i j ≐ compress F m (cell A i j) e d := by
  refine (table_lookup compressedBody h k (pairT (pairT F m) (pairT A (pairT e d))) i j hi hj).eqTrans ?_
  ipra_eval [compressedBody]

#print axioms compressed_at

end LeanProofs.IPRA.Analysis.RationalScalarRows
