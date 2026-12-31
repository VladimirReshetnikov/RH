import IPRADerivations.Analysis.Polynomials.CompanionMatrices.QuadraticMonicPairCommutation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRegularAdjoint

/-! # Commutation of cyclotomic multiplication blocks

Each block has two signed polynomial actions in the common cyclotomic
power basis. The two blocks may come from arrays of different sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody
open CyclotomicTraceDerivative (integral_basis)
open QuadraticMonicBlocks (representsPair commute_pair block_encodes)
open RationalMonicAction (signedMatrix subst_signedMatrix)
open RationalSignedPowerBasis (polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem target_represents_pair (A : QBody) (P U V x p i j : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    let z := pairT (i*U+j) (pairT p x)
    Γ ⊢[PRAAx] representsPair (tile (target A)) (phi P)
      (signedMatrix A.re (cyclotomicRow P) (phi P) z)
      (signedMatrix A.im (cyclotomicRow P) (phi P) z)
      (tileArgs (phi P) i j (pairT p (frameArgs P U V x))) := by
  intro z
  unfold representsPair
  ipra_enter [hh,hk] with [hp] using [z,subst_signedMatrix,subst_cyclotomicRow,phi,
    tileArgs,frameArgs,subst_pairT]
  ipra_scope [h,k] _ Δ shifting [P,U,V,x,p,i,j]
  exact block_encodes A (cyclotomicRow P') (phi P') h k (pairT (i'*U'+j') (pairT p' x')) _
    (integral_basis P' hp) hh hk (target_tile A P' U' V' x' p' i' j' h k hh hk)

theorem target_commute (A B : QBody) (a b : ZT n) (P U V x p i j r s h l : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] lt h (phi P))
    (hl : Γ ⊢[PRAAx] lt l (phi P)) :
    let z := tileArgs (phi P) i j (pairT p (frameArgs P U V x))
    let w := tileArgs (phi P) r s (pairT p (frameArgs P V U x))
    Γ ⊢[PRAAx] QT.eqFm (product (tile (target A)) (tile (target B)) a b (phi P) h l z w)
      (product (tile (target B)) (tile (target A)) a b (phi P) h l w z) := by
  intro z w
  let u := pairT (i*U+j) (pairT p x)
  let v := pairT (r*V+s) (pairT p x)
  exact commute_pair _ _ a b (cyclotomicRow P)
    (polynomial A.re (phi P) u) (polynomial A.im (phi P) u)
    (polynomial B.re (phi P) v) (polynomial B.im (phi P) v) (phi P) h l z w hh hl
    (target_represents_pair A P U V x p i j hp) (target_represents_pair B P V U x p r s hp)

#print axioms target_represents_pair
#print axioms target_commute

end LeanProofs.IPRA.Analysis.CyclotomicFrame
