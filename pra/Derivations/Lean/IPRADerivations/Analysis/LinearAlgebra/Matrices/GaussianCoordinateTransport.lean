import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKroneckerOperations

/-! # Computing with matrices in two systems of generators

If R X = Y B and Z = X C, then R Z = Y (B C). A single nonzero
entry of this image witnesses that B is nonzero. Neither argument
requires independence of the generating columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCoordinateTransport

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianKroneckerOperations (matZero matZero_at rightMap_zero_left rightMap_zero_right)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same read chain flip assoc pre post)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R X Y Z B C m k N K L i j : PTm n}

theorem transport
    (map : Γ ⊢[PRAAx] same (rightMap R X k m N) (rightMap Y B k K N) k N)
    (input : Γ ⊢[PRAAx] same Z (rightMap X C m N L) m L) :
    Γ ⊢[PRAAx] same (rightMap R Z k m L) (rightMap Y (rightMap B C K N L) k K L) k L :=
  ipra_chain chain with flip [pre R k input,← assoc R X C k m N L,post C L map,assoc Y B C k K N L]

theorem nonzero_of_entry
    (image : Γ ⊢[PRAAx] same Z (rightMap Y (rightMap B C K N L) k K L) k L)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j L)
    (nz : Γ ⊢[PRAAx] neg (cell Z i j ≐ qzero)) :
    Γ ⊢[PRAAx] neg (same B (matZero K N) K N) := by
  refine .impI (nz.wk.impE ?_)
  have h : same B (matZero K N) K N :: Γ ⊢[PRAAx] same B (matZero K N) K N := Prf.hyp0
  have zeroed := chain (post C L h) (rightMap_zero_left C K N L)
  have e := chain image.wk (chain (pre Y k zeroed) (rightMap_zero_right Y k K L))
  exact (read e hi.wk hj.wk).eqTrans (matZero_at _ _ _ _ hi.wk hj.wk)

#print axioms transport
#print axioms nonzero_of_entry

end LeanProofs.IPRA.Analysis.GaussianCoordinateTransport
