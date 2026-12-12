import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedAnnihilator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSource

/-! Compute the two local digit budgets from the actual factors.
On the padded part of the prime range the total signed allowance
is zero, while the local portion assigned to the quotient remains
that returned by the share program. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedPrograms

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (select subst_select select_one select_zero)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open LeanProofs.IPRA.Signum (sg)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedAnnihilator (loss test digits)
open TerminalIndexedSource (Programs factors)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalSource (exponent)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two recurrence coefficient lists replace the two external
digit choices. Each list is a function of the prime and datum. -/
structure Input where
  columns : TerminalWeightedSource.Programs
  Z : PTm 1
  C : PTm 1
  Y : PTm 2
  U : PTm 2
  D : PTm 2
  leftRelation : PTm 2
  rightRelation : PTm 2
  share : ZB

variable (z : Input)

def left (F m S : PTm 1) (p x : PTm n) (e : ZT n) :=
  loss p (scalarAt F x) (scalarAt m x) (inst2 z.Y p x) (scalarAt S x) (e-z.share.val p x)

def right (F m S : PTm 1) (p x : PTm n) :=
  loss p (scalarAt F x) (scalarAt m x) (inst2 z.U p x) (scalarAt S x) (z.share.val p x)

def choice (a : ZB) (c F m S N : PTm 1) (p x : PTm n) :=
  select (sg (monus (scalarAt N x) p)) (left z F m S p x (ZT.ofNat zero))
    (left z F m S p x (exponent a c p x))

def programs (a : ZB) (c F m S N : PTm 1) : Programs where
  columns := z.columns
  Z := z.Z
  C := z.C
  Y := z.Y
  U := z.U
  D := z.D
  share := z.share
  leftDigits := choice z a c F m S N (var 0) (var 1)
  rightDigits := right z F m S (var 0) (var 1)

private theorem subst_loss {k : ℕ} (σ : Fin n → PTm k) (p F m G S : PTm n) (a : ZT n) :
    Syn.subst σ (loss p F m G S a) = loss (Syn.subst σ p) (Syn.subst σ F) (Syn.subst σ m)
      (Syn.subst σ G) (Syn.subst σ S) (a.subst σ) := by
  simp only [loss,TerminalIndexedClearing.subst_loss,subst_rows,ZT.subst]

private theorem subst_val {k : ℕ} (σ : Fin n → PTm k) (b : ZB) (p x : PTm n) :
    ZT.subst σ (b.val p x) = b.val (Syn.subst σ p) (Syn.subst σ x) := by
  simp only [ZB.val,ZT.subst,subst_inst2]

theorem left_at (a : ZB) (c F m S N : PTm 1) (p x : PTm n) :
    inst2 (programs z a c F m S N).leftDigits p x = choice z a c F m S N p x := by
  change Syn.subst ![p,x] (choice z a c F m S N (var 0) (var 1)) = _
  simp only [choice,left,exponent,subst_select,sg,PTm.subst_succ,PTm.subst_monus,subst_scalarAt,subst_loss,
    ZT.subst_sub,ZT.subst_mul,ZT.subst_neg,ZT.subst_ofNat,subst_val,subst_inst2,
    PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem right_at (a : ZB) (c F m S N : PTm 1) (p x : PTm n) :
    inst2 (programs z a c F m S N).rightDigits p x = right z F m S p x := by
  change Syn.subst ![p,x] (right z F m S (var 0) (var 1)) = _
  simp only [right,subst_loss,subst_scalarAt,subst_val,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

def tests (p F m X S x : PTm n) (e : ZT n) :=
  let b := z.share.val p x
  coefficients p F m ⋏
  TerminalIndexedPrice.relations F m X (inst2 z.Y p x) (inst2 z.U p x)
    (scalarAt z.Z x) (scalarAt z.C x) (inst2 z.D p x) ⋏
  test p F m (inst2 z.Y p x) S (inst2 z.leftRelation p x) (e-b) ⋏
  test p F m (inst2 z.U p x) S (inst2 z.rightRelation p x) b

private def checked (p F m G S v a b : PTm n) :=
  TerminalLocalCompanion.rows p (TerminalIndexedOrbit.vector p (rows F m) (rows G m) m S a b v
    (succ (m*v))) m
ipra_subst checked [TerminalLocalCompanion.subst_rows]

private theorem move (p F m G S C v : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m G S C a) (eq : Γ ⊢[PRAAx] v ≐ loss p F m G S a) :
    Γ ⊢[PRAAx] TerminalIndexedPrice.digits p F m G S v a := by
  change Γ ⊢[PRAAx] checked p F m G S v a.pos a.neg
  ipra_rw [eq]
  exact digits p F m G S C a hp hm h

theorem produce (a : ZB) (c F m S N : PTm 1) (p X x : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (h : Γ ⊢[PRAAx] tests z p (scalarAt F x) (scalarAt m x) X (scalarAt S x) x e)
    (eq : Γ ⊢[PRAAx] choice z a c F m S N p x ≐ left z F m S p x e) :
    Γ ⊢[PRAAx] factors (programs z a c F m S N) p (scalarAt F x) (scalarAt m x) X (scalarAt S x) x e := by
  unfold factors
  rw [left_at,right_at]
  unfold tests at h
  ipra_rcases h as ⟨hf,rel,l,r⟩
  exact .andI hf (.andI rel (.andI (move _ _ _ _ _ _ _ _ hp hm l eq)
    (digits _ _ _ _ _ _ _ hp hm r)))

theorem early (a : ZB) (c F m S N : PTm 1) (p X x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (hi : Γ ⊢[PRAAx] lt p (scalarAt N x))
    (h : Γ ⊢[PRAAx] tests z p (scalarAt F x) (scalarAt m x) X (scalarAt S x) x (exponent a c p x)) :
    Γ ⊢[PRAAx] factors (programs z a c F m S N) p (scalarAt F x) (scalarAt m x) X
      (scalarAt S x) x (exponent a c p x) :=
  produce z a c F m S N p X x _ hp hm h (select_one _ _ _ (sg_lt hi))

theorem late (a : ZB) (c F m S N : PTm 1) (p X x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt m x))
    (hi : Γ ⊢[PRAAx] le (scalarAt N x) p)
    (h : Γ ⊢[PRAAx] tests z p (scalarAt F x) (scalarAt m x) X (scalarAt S x) x (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] factors (programs z a c F m S N) p (scalarAt F x) (scalarAt m x) X
      (scalarAt S x) x (ZT.ofNat zero) :=
  produce z a c F m S N p X x _ hp hm h (select_zero _ _ _ (sg_le hi))

#print axioms early
#print axioms late

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedPrograms
