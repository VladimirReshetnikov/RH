import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDivision

/-! An entrywise test on the unscaled rational action in the
local basis. A zero coefficient requires no valuation estimate.
All primes use one fixed rational matrix and power. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula bounded_reflection)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow)
open RationalMatrixProductDeterminant (product subst_product)
open RationalMonicPlaceIntegralCertificate (denominatorSyntax denominatorBit)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalLocalDirections (diagonal subst_diagonal)
open TerminalLocalFees (targets target_at)
open TerminalLocalLattice (action)
open TerminalLocalProfile (operator)
open TerminalNewtonPrefix (subst_val subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bit (p A m : PTm n) (h : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] denominatorBit p A m ≐ one := by
  apply (bounded_reflection (denominatorSyntax (var 0) (var 1) (var 2)) ![p,A,m]).iffMpr
  simpa only [denominatorSyntax,formula,integralMatrix,integralRow,integral,dvd,Fm.subst_all,Fm.subst_imp,
    subst_neg,Fm.subst_eq,subst_lt,rem,subst_ap2,PTm.subst_zero,RationalSupMetric.subst_denominatorOf,
    subst_cell,Syn.subst_var,Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h

def price (a E : ZB) (F : PTm 1) (p x Y i j : PTm n) :=
  nonzero (cell Y i j) ⟶ zle (ZT.ofNat (scalarAt F x)*a.val p x)
    (value p (cell Y i j)+E.val i (pairT p x))

def line (a E : ZB) (F : PTm 1) (p m x Y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ price a E F (Syn.shift p) (Syn.shift x)
    (Syn.shift Y) (Syn.shift i) (var 0))

def priced (a E : ZB) (F : PTm 1) (p m x Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ line a E F (Syn.shift p) (Syn.shift m)
    (Syn.shift x) (Syn.shift Y) (var 0))

ipra_subst price [subst_cell,subst_nonzero,subst_value,subst_val,subst_zle,subst_scalarAt]
ipra_subst line [Syn.subst_shift,Syn.shift_subst,subst_price]
ipra_subst priced [Syn.subst_shift,Syn.shift_subst,subst_line]

theorem at_entry (a E : ZB) (F : PTm 1) (p m x Y i j : PTm n)
    (h : Γ ⊢[PRAAx] priced a E F p m x Y)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] nonzero (cell Y i j) ⟶ zle ((targets a E F).val i (pairT p x))
      (value p (cell Y i j)) := by
  ipra_specialize h at i as row with [hi] using [priced,subst_line]
  ipra_specialize row at j as active with [hj] using [line,subst_price]
  ipra_enter [nz] with [active]
  have eq := target_at (Γ := nonzero (cell Y i j) :: Γ) a E F i p x
  ipra_zle zsl (active.impE nz) with -ZT.toZ_eq eq

theorem integral_action (a E : ZB) (F : PTm 1) (p m x Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] priced a E F p m x Y) :
    Γ ⊢[PRAAx] denominatorBit p (product (diagonal (targets a E F) p m (pairT p x)) Y m) m ≐ one := by
  apply bit
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,h] using [subst_product,subst_diagonal,subst_pairT,Fermat.subst_prime,subst_priced]
  ipra_scope [i,j] sh Δ shifting [p,m,x,Y]
  exact TerminalLocalDivision.integral_at (targets a E F) p' m' (pairT p' x') Y' i j hp hi hj
    (at_entry _ _ _ _ _ _ _ _ _ h hi hj)

def checks (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    action (operator (scalarAt A z) (scalarAt m z) (scalarAt F z))
      (inst2 B (var 0) z) (inst2 Y (var 0) z) (scalarAt m z) ⋏
    priced a E F (var 0) (scalarAt m z) z (inst2 Y (var 0) z))

theorem checked (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] checks a E A m F B Y N x) :
    Γ ⊢[PRAAx] TerminalLocalFees.checks a E A m F B Y N x := by
  dsimp only [TerminalLocalFees.checks]
  ipra_enter [hi,hp]
  have here := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI here.andE₁ (integral_action a E F _ _ _ _ hp here.andE₂)

#print axioms checked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalCells
