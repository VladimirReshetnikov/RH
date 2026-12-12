import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedEnergy

/-! Finite real and complex Cauchy inequalities for signed arrays.
Both channels are kept over a common denominator. The scalar read
by the complex estimate is the real part of the Hermitian pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSignedCauchy

open_ipra
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (cs_alg)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_tri zabs_congr)
open SpreadRamifiedDifference (energy mass square square_at subst_energy subst_mass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (a b : ZB) : ZB :=
  let w := (⟨a.pos,a.neg⟩ : ZT 2) * (⟨b.pos,b.neg⟩ : ZT 2)
  ⟨w.pos,w.neg⟩

theorem product_at (a b : ZB) (i x : PTm n) :
    (product a b).val i x = a.val i x * b.val i x := by
  change ZT.subst ![i,x] ((⟨a.pos,a.neg⟩ : ZT 2) * (⟨b.pos,b.neg⟩ : ZT 2)) = _
  rw [ZT.subst_mul]
  rfl

theorem combine (u v w A B C D : PTm n)
    (hu : Γ ⊢[PRAAx] le (u*u) (A*B)) (hv : Γ ⊢[PRAAx] le (v*v) (C*D))
    (hw : Γ ⊢[PRAAx] le w (u+v)) :
    Γ ⊢[PRAAx] le (w*w) ((A+C)*(B+D)) := by
  have cs := cs_alg (α := one) hu hv
  exact le_trans (Common.mul_le_mul hw hw) (le_congr (by ipra_ring) (by ipra_ring) cs)

private theorem next (a b : ZB) (i x : PTm n)
    (ih : Γ ⊢[PRAAx] le (mass (product a b) i x*mass (product a b) i x)
      (energy a i x*energy b i x)) :
    Γ ⊢[PRAAx] le (mass (product a b) (succ i) x*mass (product a b) (succ i) x)
      (energy a (succ i) x*energy b (succ i) x) := by
  have tri := zabs_tri (ZB.toZ_sum_succ (Γ := Γ) (product a b) i x)
  refine le_congr (.eqRefl _) (congrMul (sum_succ' _ _ _).eqSymm (sum_succ' _ _ _).eqSymm)
    (combine _ _ _ _ _ _ _ ih ?_ tri)
  rw [square_at,square_at,product_at]
  ipra_rw* [Foundations.GapDecision.zabs_mul]
  ipra_le!

theorem real (a b : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] le (mass (product a b) N x*mass (product a b) N x)
      (energy a N x*energy b N x) := by
  ipra_induct N using [subst_mass,subst_energy]
  · have e : Γ ⊢[PRAAx] mass (product a b) zero x ≐ zero :=
      (zabs_congr (u := (product a b).sum zero x) (v := ZT.ofNat zero)
        (by simp [ZB.toZ_sum_zero])).eqTrans (Foundations.GapDecision.zabs_ofNat zero)
    ipra_rw [e]
    ipra_le!
  · ipra_step [ih] using [subst_mass,subst_energy]
    exact next _ _ _ _ ih

def dot (a b u v : ZB) (N x : PTm n) :=
  (product a u).sum N x + (product b v).sum N x

theorem complex (a b u v : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] le (zabs (dot a b u v N x)*zabs (dot a b u v N x))
      ((energy a N x+energy b N x)*(energy u N x+energy v N x)) := by
  refine combine _ _ _ _ _ _ _ (real a u N x) (real b v N x) ?_
  exact zabs_tri (ZT.toZ_add _ _)

#print axioms complex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSignedCauchy
