import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisGrid
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameRestriction

/-! # Local translation tests for two finite-support points

Store the target description first and the source description second.
Their selectors ignore the local prime and the working modulus. Only
the last reduction of the product identities depends on that modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (pointReader pairedBasis subst_pairedBasis basis_grid frame_tests_of_grids
  order_field target_field source_field frameArgs diagonalArgs frameTests adjoint
  orderField targetField sourceField)
open ModularArithmetic.PrimePowerCRT (part_positive)
open Primes (prime)
open RationalDoubleCoset (isometricPoint subst_isometricPoint)
open RationalKrylovMatrix (krylov subst_krylov)
open RationalQuadratic (pointBasisInput subst_pointBasisInput basisScale subst_basisScale)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2}
  {E a C Q P T X D R U V t u p : PTm n}

private def payload : PTm 1 := sndT (sndT (sndT (sndT (sndT (sndT (var 0))))))

def targetPoint (F : PTm 2) := pointReader F (fstT payload)
def sourcePoint (G : PTm 2) := pointReader G (sndT payload)

def pointPair (J m U V D t R u : PTm n) :=
  pairT (pointBasisInput J U m D t) (pointBasisInput J V m R u)

ipra_subst pointPair [subst_pairT,subst_pointBasisInput]

private theorem read_left (Q P U V d K b c : PTm n) :
    Γ ⊢[PRAAx] inst1 (fstT payload) (translatedFrame Q P U V d K (pairT b c)) ≐ b := by
  simp only [inst1,payload,subst_fstT,subst_sndT,Syn.subst_var,translatedFrame,frameArgs,diagonalArgs]
  ipra_eval!

private theorem read_right (Q P U V d K b c : PTm n) :
    Γ ⊢[PRAAx] inst1 (sndT payload) (translatedFrame Q P U V d K (pairT b c)) ≐ c := by
  simp only [inst1,payload,subst_sndT,Syn.subst_var,translatedFrame,frameArgs,diagonalArgs]
  ipra_eval!

theorem point_tests (d K : PTm n) {M : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one M)
    (g : Γ ⊢[PRAAx] pairedBasis E a C Q P T X)
    (f : Γ ⊢[PRAAx] isometricPoint F E a (basisTraceGram E C (two*phi P)) U (two*phi P) D t)
    (r : Γ ⊢[PRAAx] isometricPoint G E a (basisTraceGram E C (two*phi P)) V (two*phi P) R u) :
    let m := phi P
    let J := krylov T X m
    let l := ZT.ofNat (basisScale F J U m D t)
    let h := ZT.ofNat (basisScale G J V m R u)
    let z := translatedFrame Q P U V d K (pointPair J m U V D t R u)
    let A := targetPoint F
    let B := sourcePoint G
    Γ ⊢[PRAAx] frameTests A (adjoint A orderField targetField) B (adjoint B orderField sourceField)
      (l*l) (h*h) Q P U V z M p := by
  let m := phi P
  let J := krylov T X m
  let b := pointBasisInput J U m D t
  let c := pointBasisInput J V m R u
  let y := diagonalArgs Q d K (pairT b c)
  have ho := order_field (Γ := Γ) P U V y
  have left := basis_grid V g f (read_left Q P U V d K b c) ho (target_field P U V y) hp
  have right := basis_grid U g r (read_right Q P U V d K b c) ho (source_field P U V y) hp
  exact frame_tests_of_grids g.andE₁ hm left right

theorem point_factors (d K : PTm n) (g : Γ ⊢[PRAAx] pairedBasis E a C Q P T X)
    (f : Γ ⊢[PRAAx] isometricPoint F E a (basisTraceGram E C (two*phi P)) U (two*phi P) D t)
    (r : Γ ⊢[PRAAx] isometricPoint G E a (basisTraceGram E C (two*phi P)) V (two*phi P) R u) :
    let m := phi P
    let J := krylov T X m
    Γ ⊢[PRAAx] unitaryFactors (targetPoint F) (sourcePoint G) Q P U V d
      (basisScale F J U m D t) (basisScale G J V m R u) K (pointPair J m U V D t R u) := by
  dsimp only
  unfold unitaryFactors frameFactors
  ipra_enter [_hl,hp,_hd] with [g,f,r] using [subst_pairedBasis,subst_isometricPoint,
    subst_basisTraceGram,subst_basisScale,subst_krylov,subst_pointPair,phi,translatedFrame,
    frameArgs,diagonalArgs,subst_pairT,liftZ,ZT.subst_mul,ZT.subst_ofNat]
  exact point_tests _ _ hp (part_positive _ _ hp) g f r

#print axioms subst_pointPair
#print axioms point_tests
#print axioms point_factors

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
