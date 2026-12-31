import IPRADerivations.DiophantineNumberTheory.QuadraticPowerCollision
import IPRADerivations.Algebra.QuadraticFractionRows

/-! # Multiplying a column by a power of a quadratic generator

For β² = β − T the signed recursion acts independently on each
entry of f + βg. A single divisibility test handles an arbitrary
positive denominator H. Clearing a principal level of norm D at
the same time requires modulus H D. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (entry integral integralBit principalBit dividesColumn fraction_column)
open SignedEuclidean (remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def args (T k x : PTm n) := pairT T (pairT k x)

ipra_subst args [subst_pairT]

def leftRow (f g : ZB) : ZB :=
  ZB.bundle (k := 2) (left (var 1) (var 2) (f.val (var 0) (var 3)) (g.val (var 0) (var 3)))

def rightRow (f g : ZB) : ZB :=
  ZB.bundle (k := 2) (right (var 1) (var 2) (f.val (var 0) (var 3)) (g.val (var 0) (var 3)))

theorem leftRow_at (f g : ZB) (T k x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((leftRow f g).val j (args T k x)) (left T k (f.val j x) (g.val j x)) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 2)
    (left (var 1) (var 2) (f.val (var 0) (var 3)) (g.val (var 0) (var 3))) j ![T,k,x]
  simp only [subst_left,ZB.subst_val] at e
  exact e

theorem rightRow_at (f g : ZB) (T k x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((rightRow f g).val j (args T k x)) (right T k (f.val j x) (g.val j x)) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 2)
    (right (var 1) (var 2) (f.val (var 0) (var 3)) (g.val (var 0) (var 3))) j ![T,k,x]
  simp only [subst_right,ZB.subst_val] at e
  exact e

private def actionLaw (T k : PTm n) (u v : ZT n) :=
  QT.eqFm ⟨left T k u v, right T k u v⟩
    (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T k) ⟨u,v⟩)

ipra_subst actionLaw [QT.eqFm,QT.mul,power,ZT.subst_eq,ZT.subst_add,ZT.subst_mul,
  ZT.subst_neg,ZT.subst_ofNat,subst_left,subst_right,subst_powerRe,subst_powerIm]

private theorem action_next (T k : PTm n) (u v : ZT n)
    (ih : Γ ⊢[PRAAx] actionLaw T k u v) : Γ ⊢[PRAAx] actionLaw T (succ k) u v := by
  have p := step (Γ := Γ) T k u v
  have q := step (Γ := Γ) T k (ZT.ofNat one) (ZT.ofNat zero)
  unfold actionLaw at ih ⊢
  refine .andI ?_ ?_
  · ipra_zlc [QT.mul,power,powerRe,powerIm] p.andE₁ - 𝔞 T * ih.andE₂ -
      ZT.toZ Γ u * q.andE₁ + ZT.toZ Γ (ZT.ofNat T * v) * q.andE₂
  · ipra_zlc [QT.mul,power,powerRe,powerIm] p.andE₂ + ih.andE₁ + ih.andE₂ -
      ZT.toZ Γ v * q.andE₁ - ZT.toZ Γ (u+v) * q.andE₂

/-- Iteration from any initial pair is multiplication by the power computed from (1,0). -/
theorem power_action (T k : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] QT.eqFm ⟨left T k u v, right T k u v⟩
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T k) ⟨u,v⟩) := by
  change Γ ⊢[PRAAx] actionLaw T k u v
  ipra_induct k (by exact ⟨trivial,trivial⟩) using [subst_actionLaw]
  · have p := initial (Γ := Γ) T u v
    have q := initial (Γ := Γ) T (ZT.ofNat one) (ZT.ofNat zero)
    unfold actionLaw
    refine .andI ?_ ?_
    · ipra_zlc [QT.mul,power,powerRe,powerIm] p.andE₁ - ZT.toZ Γ u * q.andE₁ +
        ZT.toZ Γ (ZT.ofNat T * v) * q.andE₂
    · ipra_zlc [QT.mul,power,powerRe,powerIm] p.andE₂ - ZT.toZ Γ v * q.andE₁ -
        ZT.toZ Γ (u+v) * q.andE₂
  · ipra_step [ih] using [subst_actionLaw]
    exact action_next _ _ _ _ ih

theorem power_entry (f g : ZB) (T k x j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (entry (leftRow f g) (rightRow f g) j (args T k x))
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T k) (entry f g j x)) := by
  have h := power_action (Γ := Γ) T k (f.val j x) (g.val j x)
  exact .andI (ZT.eq_trans (leftRow_at f g T k x j) h.andE₁)
    (ZT.eq_trans (rightRow_at f g T k x j) h.andE₂)

theorem integral_power (f g : ZB) (N T k H x : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] Fm.iff (le one (integralBit (leftRow f g) (rightRow f g) H N (args T k x)))
      (Fm.all (lt (var 0) (Syn.shift N) ⟶
        integral ⟨left (Syn.shift T) (Syn.shift k) (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift x)),
          right (Syn.shift T) (Syn.shift k) (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift x))⟩
          (Syn.shift H))) := by
  refine (ZB.testDiv_join (leftRow f g) (rightRow f g) N N (args T k x) (args T k x) H hh).iffTrans
    ((ZB.both_iff _ _ _ _ _ _).iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)))
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift H) := by
    simpa [Fm.shift,Syn.shift] using hh.shift
  simp only [Syn.shift,subst_args]
  exact .iffAnd (.eqIff (remainder_congr pos (leftRow_at f g _ _ _ _)) (.eqRefl _))
    (.eqIff (remainder_congr pos (rightRow_at f g _ _ _ _)) (.eqRefl _))

theorem power_column (f g : ZB) (π : QT n) (N T k H D x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) π) (ZT.ofNat D)) :
    let a := -ZT.ofNat T
    let b : ZT n := ZT.ofNat one
    let u := args T k x
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit (leftRow f g) (rightRow f g) a b π (H*D) N u))
      ((Fm.all (lt (var 0) (Syn.shift N) ⟶
        integral ⟨left (Syn.shift T) (Syn.shift k) (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift x)),
          right (Syn.shift T) (Syn.shift k) (f.val (var 0) (Syn.shift x)) (g.val (var 0) (Syn.shift x))⟩
          (Syn.shift H))) ⋏
        dividesColumn (ZB.quotientRow (leftRow f g)) (ZB.quotientRow (rightRow f g))
          a b π D N (pairT H u)) :=
  (fraction_column (leftRow f g) (rightRow f g) _ _ π D H N (args T k x) hd hh hn).iffTrans
    (.iffAnd (integral_power f g N T k H x hh) (.iffRefl _))

#print axioms subst_args
#print axioms leftRow_at
#print axioms rightRow_at
#print axioms power_action
#print axioms power_entry
#print axioms integral_power
#print axioms power_column

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
