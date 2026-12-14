import IPRADerivations.Algebra.DividedPowers.PointMultiple

/-! # Represent all positive integer multiples by bounded-degree polynomials

At step i add the initial representation on the left to the
representation at speed (i+1)r. The only induction predicate is
the pair of polynomial evaluation equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

omit [Coefficients] in
def withIndex (φ : Fm PTm (n+1)) : TableContext (φ :: Γ.map Fm.shift) where
  q := Syn.shift c.q
  F := Syn.shift c.F
  R := Syn.shift c.R
  S := Syn.shift c.S
  N := Syn.shift c.N
  hq := by simpa [Syn.shift] using (Order.shift_le c.hq).wk
  hF := by simpa [Syn.shift] using (Order.shift_le c.hF).wk
  hR := by simpa only [Syn.shift,pw,subst_ap2] using (Order.shift_lt c.hR).wk

variable [ModularCoefficients]

theorem point_multiples (a X Y r x y i : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (fixed : Γ ⊢[PRAAx] coeffScale c.q c.F one r ≐ r)
    (p : Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y r x y)
    (add : ∀ (φ : Fm PTm (n+1)) (s : PTm (n+1)),
       sumAt (withIndex c φ) (Syn.shift a) (Syn.shift X) (Syn.shift Y) (Syn.shift r) s) :
    Γ ⊢[PRAAx] multipleAt c.q c.F c.R c.S c.N a X Y r x y i := by
  ipra_induct i (⟨trivial,trivial⟩) using [subst_multipleAt]
  · exact multiple_initial _ _ _ _ _ _ _ _ _ _ _ fixed p
  · ipra_step [ih] with [low,hx,fixed,p] using
      [subst_multipleAt,subst_jetVanish,subst_entry,subst_coeffZero,subst_coeffScale,subst_representsPoint]
    exact multiple_step (withIndex c _) (Syn.shift a) (Syn.shift X) (Syn.shift Y)
      (Syn.shift r) (Syn.shift x) (Syn.shift y) (var 0) low hx fixed p (add _ _) ih

#print axioms point_multiples

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
