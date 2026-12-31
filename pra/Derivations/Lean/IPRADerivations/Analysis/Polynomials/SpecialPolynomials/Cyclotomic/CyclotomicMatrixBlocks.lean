import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicBlocks
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceResidues

/-! # Two local frames with cyclotomic coefficients

Supply the coefficients of the cleared inverse target and the
cleared source in the same ascending power basis. On the left
we need the whole regular action. On the right only the first
column of each block is needed, so read the coefficients directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicTraceDerivative (integral_basis)
open QuadraticMonicBlocks (regular regularArgs regular_at regular_first block_encodes encodes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameArgs (P U V x : PTm n) := pairT P (pairT U (pairT V x))

private def targetBody (A : QBody) : QT 7 :=
  let P := var 3
  (regular A).cell (var 1) (var 0)
    (regularArgs (cyclotomicRow P) (phi P) (var 4) (pairT (var 2) (var 6)))

def target (A : QBody) := QBody.bundle (targetBody A)

private def sourceBody (B : QBody) : QT 7 :=
  let m := phi (var 3)
  B.cell (quo (var 1) m*var 5+var 0) (rem (var 1) m) (pairT (var 2) (var 6))

def source (B : QBody) := QBody.bundle (sourceBody B)

theorem target_read (A : QBody) (P U V x p r s : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((target A).cell r s (pairT p (frameArgs P U V x)))
      ((regular A).cell r s (regularArgs (cyclotomicRow P) (phi P) U (pairT p x))) := by
  have e := QBody.bundle_at (Γ := Γ) (targetBody A) s ![r,p,P,U,V,x]
  simp only [targetBody,QBody.cell,QBody.val,regularArgs,ZB.subst_val,subst_pairT,
    subst_cyclotomicRow,phi,subst_ap2] at e
  exact e

theorem target_encodes (A : QBody) (P U V x p i j h k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P)) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] encodes A (cyclotomicRow P) (phi P) h k (pairT (i*U+j) (pairT p x))
      ((target A).cell (i*phi P+h) (j*phi P+k) (pairT p (frameArgs P U V x))) := by
  have e := target_read (Γ := Γ) A P U V x p (i*phi P+h) (j*phi P+k)
  have u := regular_at A (cyclotomicRow P) (phi P) U (pairT p x) i j h k hh hk
  exact block_encodes _ _ _ _ _ _ _ (integral_basis _ hp) hh hk
    (.andI (ZT.eq_trans e.andE₁ u.andE₁) (ZT.eq_trans e.andE₂ u.andE₂))

theorem source_at (B : QBody) (P U V x p i j h : PTm n) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((source B).cell (i*phi P+h) j (pairT p (frameArgs P U V x)))
      (B.cell (i*V+j) h (pairT p x)) := by
  have e := QBody.bundle_at (Γ := Γ) (sourceBody B) j ![i*phi P+h,p,P,U,V,x]
  simp only [sourceBody,QBody.cell,QBody.val,ZB.subst_val,subst_pairT,PTm.subst_add,
    PTm.subst_mul,quo,rem,subst_ap2,phi] at e
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ h) hh)
  have d := div_mod_unique_at pos (congrAdd (mul_comm i (phi P)) (.eqRefl h)) hh
  have c := B.cell_congr (pairT p x) (congrAdd (congrMul d.andE₁ (.eqRefl V)) (.eqRefl j)) d.andE₂
  exact .andI (ZT.eq_trans e.andE₁ c.andE₁) (ZT.eq_trans e.andE₂ c.andE₂)

theorem source_regular (B : QBody) (P U V x p i j h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    Γ ⊢[PRAAx] QT.eqFm ((source B).cell (i*phi P+h) j (pairT p (frameArgs P U V x)))
      ((regular B).cell (i*phi P+h) (j*phi P+zero)
        (regularArgs (cyclotomicRow P) (phi P) V (pairT p x))) := by
  have e := source_at B P U V x p i j h hh
  have d := regular_first B (cyclotomicRow P) (phi P) V (pairT p x) i j h (integral_basis P hp) hh
  exact .andI (ZT.eq_trans e.andE₁ (ZT.eq_symm d.andE₁)) (ZT.eq_trans e.andE₂ (ZT.eq_symm d.andE₂))

#print axioms target_read
#print axioms target_encodes
#print axioms source_at
#print axioms source_regular

end LeanProofs.IPRA.Analysis.CyclotomicFrame
