import IPRADerivations.Core.GuardedEquivalence
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFormalDifferent
import IPRADerivations.DiophantineNumberTheory.QuadraticReconstruction
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSplit

/-! # A multiplier at the two roots of a quadratic order

In the cyclotomic power basis, multiply by Φ′ on the branch
where β is nilpotent and by 1 on the other branch. Recover the
two quadratic coordinates by interpolation coefficient by coefficient.
The resulting zero test agrees with the trace lattice criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (rootColumn complementZero)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
  (intercept slope project interpolate_left interpolate_right interpolate_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplierValue (f g : ZB) (P r k x i : PTm n) : QT n :=
  let u := (applyDifferent (rootColumn f g)).val i (formalArgs P (pairT r x))
  let v := project r (f.val i x) (g.val i x)
  ⟨intercept r k u v,slope r k u v⟩

theorem multiplier_branches (f g : ZB) (P r k Q x i : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] dvd Q (pw r k)) :
    let z := multiplierValue f g P r k x i
    Γ ⊢[PRAAx] ZT.eq (z.re + ZT.ofNat r * z.im)
      ((applyDifferent (rootColumn f g)).val i (formalArgs P (pairT r x))) ⋏
        (remainder (project r z.re z.im) Q ≐ remainder (project r (f.val i x) (g.val i x)) Q) :=
  .andI (interpolate_left _ _ _ _) (interpolate_right _ _ _ _ _ hq hr)

def multiplierZero (f g : ZB) (P r k Q x : PTm n) :=
  let z := multiplierValue f g (Syn.shift P) (Syn.shift r) (Syn.shift k) (Syn.shift x) (var 0)
  Fm.all (lt (var 0) (Syn.shift (phi P)) ⟶
    ((remainder z.re (Syn.shift Q) ≐ zero) ⋏ (remainder z.im (Syn.shift Q) ≐ zero)))

theorem multiplier_zero (f g : ZB) (P r k Q x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q) (hr : Γ ⊢[PRAAx] dvd Q (pw r k)) :
    Γ ⊢[PRAAx] Fm.iff (multiplierZero f g P r k Q x)
      (dividesProduct (rootColumn f g) P (pairT r x) Q ⋏ complementZero f g (phi P) Q r x) := by
  have h := (ZB.testDiv_iff_all _ _ _ _).iffSymm.iffTrans
    (formal_column (rootColumn f g) P (pairT r x) Q hp hq)
  unfold multiplierZero complementZero
  refine Prf.iffTrans ?_ (.iffAnd h (.iffRefl _))
  refine Prf.iffTrans (.iffAll (.iffImp (.iffRefl _) ?_)) (Prf.iffAllImpAnd _ _ _)
  simp only [Syn.shift,subst_formalArgs,subst_pairT]
  exact interpolate_zero _ _ _ _ _ (Order.shift_one_le hq)
    (by simpa [Syn.shift,pw] using Gcd.shift_dvd hr)

#print axioms multiplier_branches
#print axioms multiplier_zero

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
