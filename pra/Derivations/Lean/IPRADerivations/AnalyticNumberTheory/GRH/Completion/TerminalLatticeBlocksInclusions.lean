import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksStable

/-! One local lattice preserved by the generator and by the
charged product supplies the two integral conjugates. The same
basis is used for both inclusions. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalHorner (qzero)
open SpreadCodedMatrixAlgebra (matId matId_at subst_matId)
open SpreadCodedPAdicIntegrality (matIntegral_matId matDivisible_of_same)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup subst_matrixProduct)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries identity_entry_at)
open GaussianRationalSquareInverse (left_identity right_identity)
open GaussianRationalTransposeRank (full)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open TerminalLatticePolynomial (inversePair exactTraces annihilator adjusted subst_adjusted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preserves (p c D G V m u M s B : PTm n) :=
  shape B s s ⋏ neg (scalarDet B s ≐ qzero) ⋏ stable p B M s ⋏
    stable p B (adjusted c M D G V s m u) s
ipra_subst preserves

def lattice (p c D G V m u M s : PTm n) :=
  Fm.ex (preserves (Syn.shift p) (Syn.shift c) (Syn.shift D) (Syn.shift G) (Syn.shift V)
    (Syn.shift m) (Syn.shift u) (Syn.shift M) (Syn.shift s) (var 0))
ipra_subst lattice [Syn.subst_shift,Syn.shift_subst]

theorem choose_lattice (p c D G V m u M s B : PTm n)
    (h : Γ ⊢[PRAAx] shape B s s) (e : Γ ⊢[PRAAx] neg (scalarDet B s ≐ qzero))
    (g : Γ ⊢[PRAAx] stable p B M s)
    (z : Γ ⊢[PRAAx] stable p B (adjusted c M D G V s m u) s) :
    Γ ⊢[PRAAx] lattice p c D G V m u M s := by
  refine .exI B ?_
  simp only [subst_preserves,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact .andI h (.andI e (.andI g z))

theorem of_lattice (p c D G V m u M s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (v : Γ ⊢[PRAAx] lattice p c D G V m u M s) :
    Γ ⊢[PRAAx] basis p c D G V m u M s := by
  ipra_obtain w := v with [hp,hs] using [Fermat.subst_prime,subst_adjusted,subst_basis]
  unfold preserves at w
  ipra_rcases w as ⟨h,e,g,z⟩
  refine choose_basis _ _ _ _ _ _ _ _ _ _ _ _ (.andI hs (.andI (inverse _ _ h e) ?_))
  exact .andI (conjugate_integral _ _ _ _ hp h e g) (conjugate_integral _ _ _ _ hp h e z)

#print axioms choose_lattice
#print axioms of_lattice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
