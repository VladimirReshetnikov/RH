import IPRADerivations.Algebra.QuadraticBlockUnit
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisAction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMatrixBlocks
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerMatrix

/-! # Matrix units over the cyclotomic quotient

The input numbered (u V + v) φ(P) + k acts by Z^k in block (u,v)
and by zero elsewhere. Each entry of its nonzero block is the
integer coefficient of a reduced power. The basis itself is common
to all local parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (blockUnit blockUnitArgs block_unit_at)
open CyclotomicPowerMatrix (powerMatrix power_matrix_at coefficient coefficient_code)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianSignedAction (row row_at read subst_read code)
open RationalMonicAction (action subst_action basis_action)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerAction (P l : PTm n) :=
  action (cyclotomicRow P) (stdCol (phi P) (slot (phi P) l)) (phi P)

ipra_subst powerAction [subst_action,subst_cyclotomicRow,subst_stdCol,subst_slot,phi]

theorem power_code (P h k l : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] cell (powerAction P k) h l ≐ code (coefficient P h (k+l)) :=
  (basis_action (cyclotomicRow P) (phi P) h l k hh hl hk).eqTrans
    (coefficient_code P h (k+l) hp hh)

theorem power_row (P h k l : PTm n)
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] ZT.eq (row.val k (pairT h (powerAction P l))) (coefficient P h (k+l)) := by
  refine ZT.eq_trans (row_at _ _ _) ?_
  have e := basis_action (cyclotomicRow P) (phi P) h k l hh hk hl
  ipra_rw [add_comm k l] using [ZT.subst_eq,CyclotomicPowerMatrix.subst_coefficient]
  unfold powerAction
  ipra_rw [e] using [ZT.subst_eq,subst_read]
  exact ZT.eq_refl _

private def inputBody : QT 8 :=
  let P := var 4
  (blockUnit powerMatrix).cell (var 1) (var 0)
    (pairT (var 2) (pairT (var 3) (blockUnitArgs (var 6) (phi P) P)))

def basisInput := QBody.bundle inputBody

theorem input_read (P U V x p t r s : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (basisInput.cell r s (pairT p (pairT t (frameArgs P U V x))))
      ((blockUnit powerMatrix).cell r s (pairT p (pairT t (blockUnitArgs V (phi P) P)))) := by
  have e := QBody.bundle_at (Γ := Γ) inputBody s ![r,p,t,P,U,V,x]
  simp only [inputBody,blockUnitArgs,QBody.cell,QBody.val,ZB.subst_val,subst_pairT,phi,subst_ap2] at e
  exact e

theorem input_at (P U V x p u v k i h j l : PTm n)
    (hv : Γ ⊢[PRAAx] lt v V) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (hh : Γ ⊢[PRAAx] lt h (phi P)) (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm (basisInput.cell (i*phi P+h) (j*phi P+l)
      (pairT p (pairT ((u*V+v)*phi P+k) (frameArgs P U V x))))
      (scale (ZT.ofNat (eqb i u * eqb j v)) ⟨coefficient P h (k+l),ZT.ofNat zero⟩) := by
  have e := input_read (Γ := Γ) P U V x p ((u*V+v)*phi P+k) (i*phi P+h) (j*phi P+l)
  have d := block_unit_at powerMatrix V (phi P) P p u v k i h j l hv hk hh hl
  have t := power_matrix_at (Γ := Γ) P k h l
  refine .andI (ZT.eq_trans e.andE₁ (ZT.eq_trans d.andE₁ ?_))
    (ZT.eq_trans e.andE₂ (ZT.eq_trans d.andE₂ ?_))
  · ipra_zlc [scale] ZT.toZ Γ (ZT.ofNat (eqb i u * eqb j v)) * t.andE₁
  · ipra_zlc [scale] ZT.toZ Γ (ZT.ofNat (eqb i u * eqb j v)) * t.andE₂

#print axioms power_code
#print axioms power_row
#print axioms input_read
#print axioms input_at

end LeanProofs.IPRA.Analysis.CyclotomicFrame
