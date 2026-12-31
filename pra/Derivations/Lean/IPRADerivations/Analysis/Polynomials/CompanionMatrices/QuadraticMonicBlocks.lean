import IPRADerivations.Algebra.QuadraticMatrixSlots
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedEntry

/-! # Regular representation with coefficients in a quadratic order

Store a matrix of polynomials in row-major order, with m ascending
coefficients for each entry. Each polynomial gives an m by m block.
The two signed actions are respectively the constant and generator
parts of that block over the quadratic order. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.QuadraticMonicBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianSignedAction (code)
open GaussianSignedScalar (signed_congr)
open RationalMonicAction
  (signedMatrix signedEntry subst_signedEntry signed_entry signed_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def block (A : QBody) (F m i j x : PTm n) : QT n :=
  ⟨signedEntry A.re F m i j x,signedEntry A.im F m i j x⟩

def regularArgs (F m L x : PTm n) := pairT F (pairT m (pairT L x))

private def blockBody (A : QBody) : QT 6 :=
  let m := var 3
  let s := quo (var 1) m * var 4 + quo (var 0) m
  block A (var 2) m (rem (var 1) m) (rem (var 0) m) (pairT s (var 5))

def regular (A : QBody) := QBody.bundle (blockBody A)

theorem regular_read (A : QBody) (F m L x r s : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((regular A).cell r s (regularArgs F m L x))
      (block A F m (rem r m) (rem s m) (pairT (quo r m*L+quo s m) x)) := by
  have h := QBody.bundle_at (Γ := Γ) (blockBody A) s ![r,F,m,L,x]
  simp only [blockBody,block,subst_signedEntry,quo,rem,subst_ap2,PTm.subst_add,
    PTm.subst_mul,subst_pairT] at h
  exact h

theorem regular_at (A : QBody) (F m L x i j h k : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] QT.eqFm ((regular A).cell (i*m+h) (j*m+k) (regularArgs F m L x))
      (block A F m h k (pairT (i*L+j) x)) := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ h) hh)
  have a := div_mod_unique_at pos (congrAdd (mul_comm i m) (.eqRefl h)) hh
  have b := div_mod_unique_at pos (congrAdd (mul_comm j m) (.eqRefl k)) hk
  have r := regular_read (Γ := Γ) A F m L x (i*m+h) (j*m+k)
  refine .andI (ZT.eq_trans r.andE₁ ?_) (ZT.eq_trans r.andE₂ ?_) <;> unfold block <;>
    ipra_rw [a.andE₂,b.andE₂,a.andE₁,b.andE₁] using [ZT.subst_eq,subst_signedEntry,subst_pairT] <;>
    exact ZT.eq_refl _

def encodes (A : QBody) (F m i j x : PTm n) (u : QT n) :=
  cell (signedMatrix A.re F m x) i j ≐ code u.re ⋏
  cell (signedMatrix A.im F m x) i j ≐ code u.im

theorem block_encodes (A : QBody) (F m h k x : PTm n) (u : QT n)
    (hf : Γ ⊢[PRAAx] integerRows F m zero) (hh : Γ ⊢[PRAAx] lt h m) (hk : Γ ⊢[PRAAx] lt k m)
    (hu : Γ ⊢[PRAAx] QT.eqFm u (block A F m h k x)) :
    Γ ⊢[PRAAx] encodes A F m h k x u :=
  .andI ((signed_entry A.re F m h k x hf hh hk).eqTrans (signed_congr (ZT.eq_symm hu.andE₁)))
    ((signed_entry A.im F m h k x hf hh hk).eqTrans (signed_congr (ZT.eq_symm hu.andE₂)))

theorem regular_first (A : QBody) (F m L x i j h : PTm n)
    (hf : Γ ⊢[PRAAx] integerRows F m zero) (hh : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] QT.eqFm ((regular A).cell (i*m+h) (j*m+zero) (regularArgs F m L x))
      (A.cell (i*L+j) h x) := by
  have e := regular_at A F m L x i j h zero hh (le_trans (Common.one_le_succ h) hh)
  exact .andI (ZT.eq_trans e.andE₁ (signed_first A.re _ _ _ _ hf hh))
    (ZT.eq_trans e.andE₂ (signed_first A.im _ _ _ _ hf hh))

#print axioms regular_read
#print axioms regular_at
#print axioms block_encodes
#print axioms regular_first

end LeanProofs.IPRA.Analysis.QuadraticMonicBlocks
