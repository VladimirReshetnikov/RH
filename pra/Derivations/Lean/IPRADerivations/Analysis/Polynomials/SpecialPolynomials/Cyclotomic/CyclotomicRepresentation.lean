import IPRADerivations.Algebra.QuadraticMatrixRepresentation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisRecovery

/-! # The common cyclotomic input in regular coordinates

Decode the row and column of any entry of the rectangular regular
matrix. The entry agrees with the linear combination of the
matrix units at every local parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (linear linear_congr represents slices sliceArgs)
open QuadraticMonicBlocks (regular regularArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputMatrix (W : QBody) := regular (slices W)
def inputArgs (P V r y : PTm n) :=
  regularArgs (cyclotomicRow P) (phi P) V (sliceArgs (phi P) r y)

theorem input_cell (W : QBody) (a b : ZT n) (P U V x p s t r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (ht : Γ ⊢[PRAAx] lt t (V*phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (linear basisInput W a b (U*V*phi P) s t r p (frameArgs P U V x) y)
      ((inputMatrix W).cell s t (inputArgs P V r y)) := by
  have i := ZB.rowMajor_index U (phi P) s hs
  have j := ZB.rowMajor_index V (phi P) t ht
  have c := linear_congr basisInput W a b (U*V*phi P) r p (frameArgs P U V x) y i.andE₂.andE₂ j.andE₂.andE₂
  have e := input_linear W a b P U V x p _ _ _ _ r y hp i.andE₁ j.andE₁ i.andE₂.andE₁ j.andE₂.andE₁
  have d := (inputMatrix W).cell_congr (inputArgs P V r y) i.andE₂.andE₂ j.andE₂.andE₂
  exact .andI (ZT.eq_trans c.andE₁ (ZT.eq_trans e.andE₁ (ZT.eq_symm d.andE₁)))
    (ZT.eq_trans c.andE₂ (ZT.eq_trans e.andE₂ (ZT.eq_symm d.andE₂)))

theorem input_represents (W : QBody) (a b : ZT n) (P U V x p r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] represents basisInput W (inputMatrix W) a b (U*phi P) (V*phi P) (U*V*phi P)
      r p (frameArgs P U V x) y (inputArgs P V r y) := by
  unfold represents
  ipra_enter [hs,ht] with [hp] using [frameArgs,inputArgs,regularArgs,sliceArgs,subst_pairT,
    subst_cyclotomicRow,phi]
  ipra_scope [s,t] sh Δ
  exact input_cell W _ _ (sh P) (sh U) (sh V) (sh x) (sh p) s t (sh r) (sh y) hp hs ht

#print axioms input_cell
#print axioms input_represents

end LeanProofs.IPRA.Analysis.CyclotomicFrame
