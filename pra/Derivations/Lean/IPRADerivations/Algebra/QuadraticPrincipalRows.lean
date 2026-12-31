import IPRADerivations.Algebra.QuadraticPrincipalIdeal
import IPRADerivations.Foundations.SignedRowJoin
import IPRADerivations.Foundations.SignedSumDifference
import ConciseIPRA.Interpretation

/-! # Testing a column modulo a principal ideal of a quadratic order

Multiply each entry by the conjugate of the generator. The real and
imaginary coordinates, concatenated into one signed row, can now be
tested modulo its norm. The successful test supplies an integral
quotient for each entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.Foundations
open SignedSumDifference (difference)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_congr)
open LeanProofs.IPRA.ZB (testDiv testDiv_join joinArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same two-term linear form serves for both coordinates. -/
def form (f g : ZB) :=
  ZB.bundle (k := 4) ((⟨var 1,var 2⟩ : ZT 6) * f.val (var 0) (var 5) +
    (⟨var 3,var 4⟩ : ZT 6) * g.val (var 0) (var 5))

def args (u v : ZT n) (x : PTm n) := pairT u.pos (pairT u.neg (pairT v.pos (pairT v.neg x)))

theorem subst_args {m : ℕ} (σ : Fin n → PTm m) (u v : ZT n) (x : PTm n) :
    Syn.subst σ (args u v x) = args (u.subst σ) (v.subst σ) (Syn.subst σ x) := by
  simp only [args,subst_pairT,ZT.subst]

theorem form_at (f g : ZB) (u v : ZT n) (x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((form f g).val j (args u v x)) (u * f.val j x + v * g.val j x) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4) ((⟨var 1,var 2⟩ : ZT 6) * f.val (var 0) (var 5) +
    (⟨var 3,var 4⟩ : ZT 6) * g.val (var 0) (var 5)) j ![u.pos,u.neg,v.pos,v.neg,x]
  simp only [ZT.subst_add,ZT.subst_mul,ZB.subst_val] at h
  exact h

def row (f g : ZB) := ZB.join (form f g) (form f g)

def realArgs (a b : ZT n) (π : QT n) (x : PTm n) :=
  args (π.re + b * π.im) (-(a * π.im)) x

def imagArgs (π : QT n) (x : PTm n) := args (-π.im) π.re x

def rowArgs (a b : ZT n) (π : QT n) (N x : PTm n) :=
  joinArgs N (realArgs a b π x) (imagArgs π x)

def entry (f g : ZB) (j x : PTm n) : QT n := ⟨f.val j x, g.val j x⟩

theorem coordinates (f g : ZB) (a b : ZT n) (π : QT n) (j x : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm
      ⟨(form f g).val j (realArgs a b π x), (form f g).val j (imagArgs π x)⟩
      (QT.mul a b (QT.conj b π) (entry f g j x)) := by
  have u := form_at (Γ := Γ) f g (π.re + b * π.im) (-(a * π.im)) x j
  have v := form_at (Γ := Γ) f g (-π.im) π.re x j
  refine .andI ?_ ?_
  · ipra_zlc [QT.mul,QT.conj,entry,realArgs] u
  · ipra_zlc [QT.mul,QT.conj,entry,imagArgs] v

private theorem entry_test (f g : ZB) (a b : ZT n) (π : QT n) (M j x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] Fm.iff
      ((remainder ((form f g).val j (realArgs a b π x)) M ≐ zero) ⋏
        (remainder ((form f g).val j (imagArgs π x)) M ≐ zero))
      (test a b π (entry f g j x) M) := by
  have e := coordinates (Γ := Γ) f g a b π j x
  exact .iffAnd (.eqIff (remainder_congr hM e.andE₁) (.eqRefl _))
    (.eqIff (remainder_congr hM e.andE₂) (.eqRefl _))

abbrev liftZ (a : ZT n) : ZT (n+1) := a.subst (fun i => var i.succ)
abbrev liftQ (π : QT n) : QT (n+1) := ⟨liftZ π.re,liftZ π.im⟩

/-- A computed quotient for every entry in the column. -/
def dividesColumn (f g : ZB) (a b : ZT n) (π : QT n) (M N x : PTm n) :=
  let y := entry f g (var 0) (Syn.shift x)
  let z := quotient (liftZ a) (liftZ b) (liftQ π) y (Syn.shift M)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    QT.eqFm y (QT.mul (liftZ a) (liftZ b) (liftQ π) z))

theorem column_test (f g : ZB) (a b : ZT n) (π : QT n) (M N x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (row f g) (N+N) (rowArgs a b π N x) M))
      (Fm.all (lt (var 0) (Syn.shift N) ⟶
        test (liftZ a) (liftZ b) (liftQ π) (entry f g (var 0) (Syn.shift x)) (Syn.shift M))) := by
  refine (testDiv_join (form f g) (form f g) N N (realArgs a b π x) (imagArgs π x) M hM).iffTrans
    ((ZB.both_iff _ _ _ _ _ _).iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)))
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := by
    simpa [Fm.shift,Syn.shift] using hM.shift
  have e := entry_test f g (liftZ a) (liftZ b) (liftQ π)
    (Syn.shift M) (var 0) (Syn.shift x) pos
  simpa only [realArgs,imagArgs,Syn.shift,subst_args,liftQ,liftZ,
    ZT.subst_add,ZT.subst_mul,ZT.subst_neg] using e

theorem column_criterion (f g : ZB) (a b : ZT n) (π : QT n) (M N x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M)) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (row f g) (N+N) (rowArgs a b π N x) M))
      (dividesColumn f g a b π M N x) := by
  refine (column_test f g a b π M N x hM).iffTrans (.iffAll (.iffImp (.iffRefl _) ?_))
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := by
    simpa [Fm.shift,Syn.shift] using hM.shift
  have norm' : Γ.map Fm.shift ⊢[PRAAx]
      ZT.eq (norm (liftZ a) (liftZ b) (liftQ π)) (ZT.ofNat (Syn.shift M)) := by
    simpa [Fm.shift,Syn.shift,liftQ,liftZ,norm] using hπ.shift
  exact criterion _ _ _ _ _ pos norm'

theorem square_column_criterion (f g : ZB) (a b : ZT n) (π : QT n) (M N x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hπ : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat M)) :
    let d := QT.mul a b π π
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (row f g) (N+N) (rowArgs a b d N x) (M*M)))
      (dividesColumn f g a b d (M*M) N x) :=
  column_criterion f g a b _ _ _ _ (Common.one_le_mul M M hM hM) (norm_square a b π M hπ)

/-- Compare every pair of coordinates in the quotient by (π). -/
def sameColumn (f g r s : ZB) (a b : ZT n) (π : QT n) (M N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    sameResidue (liftZ a) (liftZ b) (liftQ π)
      (entry f g (var 0) (Syn.shift x)) (entry r s (var 0) (Syn.shift y)) (Syn.shift M))

private theorem subtract_at (f r : ZB) (i x y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((difference f r).val i (pairT x y)) (f.val i x - r.val i y) := by
  apply ZT.derive
  rw [SignedSumDifference.value,ZT.toZ_sub]

theorem difference_criterion (f g r s : ZB) (a b : ZT n) (π : QT n) (M N x y : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) :
    let R := row (difference f r) (difference g s)
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv R (N+N) (rowArgs a b π N (pairT x y)) M))
      (sameColumn f g r s a b π M N x y) := by
  refine (column_test _ _ a b π M N (pairT x y) hM).iffTrans (.iffAll (.iffImp (.iffRefl _) ?_))
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := by
    simpa [Fm.shift,Syn.shift] using hM.shift
  rw [shift_pairT]
  exact difference_test _ _ _ _ _ _ _ pos
    (.andI (subtract_at f r _ _ _) (subtract_at g s _ _ _))

#print axioms difference_criterion

#print axioms form_at
#print axioms column_criterion
#print axioms square_column_criterion

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
