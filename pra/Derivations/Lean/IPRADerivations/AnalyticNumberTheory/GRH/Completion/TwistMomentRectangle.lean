import IPRADerivations.Probability.FiniteCauchySchwarz
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit
import IPRADerivations.Foundations.GapDecision

/-!
# From convolution energy to a short rectangular character sum

Sum the signed rows of a rectangle using the two existing natural row
folds. If the sum of the squares of the row sums over a complete range
of `m` rows is at most `mL`, a prefix of `R ≤ m` rows has signed sum of
square at most `mLR`. Finite Cauchy–Schwarz gives the factor `R`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistMomentRectangle

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_tri)
open LeanProofs.IPRA.Probability.FiniteCauchySchwarz (cauchy_schwarz)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed sum of a body with separate natural positive and negative entries. -/
def signedSum (f : ZT 2) (N x : PTm n) : ZT n :=
  ⟨ap2 (sumF f.pos) N x, ap2 (sumF f.neg) N x⟩

private abbrev absBody (f : ZT 2) : PTm 2 := zabs f

private theorem abs_body_at (f : ZT 2) (i x : PTm n) : inst2 (absBody f) i x =
    zabs (⟨inst2 f.pos i x, inst2 f.neg i x⟩ : ZT n) := by
  simp only [absBody, zabs, ad, inst2, PTm.subst_add, PTm.subst_monus]

private def sumAbsBound (f : ZT 2) (N x : PTm n) : Fm PTm n :=
  le (zabs (signedSum f N x)) (ap2 (sumF (absBody f)) N x)

ipra_subst sumAbsBound [signedSum, zabs, ad, ZT.subst]

private theorem sum_abs_base (f : ZT 2) (x : PTm n) : Γ ⊢[PRAAx] sumAbsBound f zero x := by
  have h : ZT.toZ Γ (signedSum f zero x) = ZT.toZ Γ (ZT.ofNat zero) := by
    rw [ZT.toZ_ofNat]
    simp only [signedSum, ZT.toZ]
    rw [natEq (sum_zero (Γ := Γ) f.pos x), natEq (sum_zero (Γ := Γ) f.neg x)]
    ipra_simps
    ring
  exact le_congr ((zabs_congr h).eqTrans (zabs_ofNat zero)).eqSymm
    (sum_zero (absBody f) x).eqSymm (le_refl zero)

private theorem sum_abs_step (f : ZT 2) (N x : PTm n) (ih : Γ ⊢[PRAAx] sumAbsBound f N x) :
    Γ ⊢[PRAAx] sumAbsBound f (succ N) x := by
  let t : ZT n := ⟨inst2 f.pos N x, inst2 f.neg N x⟩
  have step : ZT.toZ Γ (signedSum f (succ N) x) =
      ZT.toZ Γ (signedSum f N x) + ZT.toZ Γ t := by
    simp only [signedSum, t, ZT.toZ]
    rw [natEq (sum_succ' (Γ := Γ) f.pos N x), natEq (sum_succ' (Γ := Γ) f.neg N x)]
    ipra_simps
    ring
  have next := sum_succ' (Γ := Γ) (absBody f) N x
  rw [abs_body_at] at next
  exact le_trans (zabs_tri step)
    (le_congr (.eqRefl _) next.eqSymm (add_le_add₂ ih (le_refl (zabs t))))

private theorem sum_abs_le (f : ZT 2) (N x : PTm n) : Γ ⊢[PRAAx] sumAbsBound f N x := by
  ipra_qfind_at N with (sumAbsBound f (var 0) (Syn.shift x)) (le_QF _ _) [subst_sumAbsBound]
  · exact sum_abs_base f x
  · exact sum_abs_step f (var 0) (Syn.shift x) Prf.hyp0

private theorem sum_one_mul (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF ((one : PTm 2)*f)) N x ≐ ap2 (sumF f) N x := by
  refine sum_congr_bounded _ _ x x N ?_
  ipra_enter [_hi]
  simpa only [inst2, Syn.shift, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, one] using
    (one_mul (inst2 f (var 0) (Syn.shift x)))

/-- The sum of squares of a signed row body over the first `N` rows. -/
def squareEnergy (f : ZT 2) (N x : PTm n) : PTm n :=
  ap2 (sumF (absBody f*absBody f)) N x

/-- The square of the signed sum is at most the length times the sum of squares. -/
theorem signed_sum_square (f : ZT 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le (zabs (signedSum f N x)*zabs (signedSum f N x))
      (N*squareEnergy f N x) :=
  le_trans (Common.mul_le_mul (sum_abs_le f N x) (sum_abs_le f N x))
    (le_congr (congrMul (sum_one_mul _ _ _) (sum_one_mul _ _ _))
      (congrMul (sum_one_body N x) (sum_one_mul _ _ _))
      (cauchy_schwarz one (absBody f) N x))

/-- An energy bound on a complete range of rows also bounds every shorter prefix. -/
theorem signed_prefix_square_of_energy (f : ZT 2) (R m x E : PTm n)
    (hR : Γ ⊢[PRAAx] le R m) (hE : Γ ⊢[PRAAx] le (squareEnergy f m x) E) :
    Γ ⊢[PRAAx] le (zabs (signedSum f R x)*zabs (signedSum f R x)) (R*E) := by
  let v := absBody f
  have e := (congrAp2 (sumF (v*v)) (eq_add_of_le hR) (.eqRefl x)).eqTrans
    (sum_split (v*v) R (monus m R) x)
  have prefixBound : Γ ⊢[PRAAx] le (squareEnergy f R x) (squareEnergy f m x) := le_of_eq_add e
  exact le_trans (signed_sum_square f R x) (mul_le_mul_left R (le_trans prefixBound hE))

private abbrev convolutionRows (f : ZT 3) : ZT 2 := ⟨oB f.pos, oB f.neg⟩

/-- The signed rectangular sum of the body `f(i,j,x)` over `i<R`, `j<L`. -/
def rectangularSum (f : ZT 3) (L R x : PTm n) : ZT n :=
  signedSum (convolutionRows f) R (pairT L x)

/-- The square energy of the inner convolutions of length `L` over `m` shifts. -/
def convolutionEnergy (f : ZT 3) (L m x : PTm n) : PTm n :=
  squareEnergy (convolutionRows f) m (pairT L x)

/-- A bound for the complete convolution energy gives the short rectangular
bound `|Σ_{i<R} Σ_{j<L} f(i,j,x)|² ≤ m L R`. -/
theorem rectangular_square_of_energy (f : ZT 3) (L R m x : PTm n)
    (hR : Γ ⊢[PRAAx] le R m) (hEnergy : Γ ⊢[PRAAx] le (convolutionEnergy f L m x) (m*L)) :
    Γ ⊢[PRAAx] le (zabs (rectangularSum f L R x)*zabs (rectangularSum f L R x)) (m*L*R) :=
  le_congr (.eqRefl _) (mul_comm R (m*L))
    (signed_prefix_square_of_energy (convolutionRows f) R m (pairT L x) (m*L) hR hEnergy)

#print axioms signed_sum_square
#print axioms signed_prefix_square_of_energy
#print axioms rectangular_square_of_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistMomentRectangle
